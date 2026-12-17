import ExactCVP.ReleaseCorrInitRun

/-! # Arbitrary placement, supported prefixes and charged costs -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

variable {W : Window} {text : Text} {E : Finset ℕ} {log : Log} {post : Memory → Prop}

/-- The log-cost price of k instructions with address width A and extra
payload width w. This is a polynomial in k, A and w. -/
def fee (A w k : ℕ) := (1 + 3*A + (w+A+3)^2) * k

def charge (W : Window) (text : Text) (pc k : ℕ) :=
  fee (max W.hi (pc + (lowered text).size)).size W.width k

/-- One witness for deterministic execution, actual fetched instructions,
prefix writes and time. No bound is assumed on the incoming clocks. -/
structure Placed (W : Window) (text : Text) (k : ℕ) (E : Finset ℕ) (log : Log)
    (post : Memory → Prop) (P : Program) (s z : State) : Prop where
  pc : z.pc = s.pc + (lowered text).size
  live : z.halted = false
  well : WellFormed z
  span : Span W (s.pc + (lowered text).size) P s z k
  output : post z.mem
  localWrites : PrefixIn text s.mem k E
  writes : WritePrefix P s k E
  frame : SameOutside E s.mem z.mem
  length : log.length = k
  logbook : Chunks.Follows P s log
  time : z.time ≤ s.time + charge W text s.pc k
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)

theorem place_exact {out : Memory} (path : ExactRun W text u out k E) (result : post out)
    (obs : Observed text u log) (len : log.length = k) (pos : 0 < k)
    (start : ∀ pc, ∃ a : ℤ, (program text pc)[0]? = some (.const 8 a)) :
    Correction.Uniform (program text) u
      (fun P s j z => Placed W text j E log post P s z) k out := by
  intro s eq live
  subst u
  obtain ⟨z, mem, pc, alive, hosts⟩ := path.steps s rfl
  refine ⟨z, mem, fun Q place => ?_⟩
  have span := hosts Q live place _ le_rfl
  obtain ⟨a, get⟩ := start s.pc
  have fetch : Q[s.pc]? = some (.const 8 a) :=
    (place 0 (List.getElem?_eq_some_iff.mp get).choose).trans get
  obtain ⟨well, peak⟩ := Correction.peak_of_first span.run pos live fetch (by simp) (by simp)
  exact ⟨pc, alive live, well, span, mem.symm ▸ result, path.writes,
    path.writes Q s rfl live place, mem.symm ▸ path.frame, len, obs Q s rfl live place,
    span.time, peak⟩

namespace Placed

variable (r : Placed W text k E log post P s z)
include r

theorem law : run P k s = PMF.pure z := r.span.run

theorem resume (j : ℕ) : run P (k+j) s = run P j z := Input.continue_run r.law j

theorem operands : AtSteps P k s (Correction.Access W.hi (charge W text s.pc k)) :=
  Correction.paid_access r.law r.span.prefix r.time

theorem during {j : ℕ} (le : j ≤ k) (hv : v ∈ (run P j s).support) :
    v.halted = false ∧ s.time ≤ v.time ∧ v.time ≤ s.time + charge W text s.pc k ∧
      v.peak ≤ max s.peak (space s.mem) + 2*charge W text s.pc k ∧ SameOutside E s.mem v.mem := by
  obtain ⟨y, hy, rest⟩ := LinftySVP.Algorithm.run_support_extend P s v le hv
  rw [r.law, PMF.mem_support_pure_iff] at hy
  subst y
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P _ v z rest
  have pay := r.time
  have top := r.peak
  refine ⟨?_, (FasterSVP.RAM.run_mono P _ s v hv).1, time.trans pay,
    by omega, r.writes.frame _ le v hv⟩
  cases stop : v.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at rest
    have live := r.live
    rw [rest, stop] at live
    contradiction

end Placed

abbrev Initialized (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) :=
  Placed (p.window m) initText (initTicks n) (initWrites p (count us) n)
    (initLog p m n (count us)) (Installed p B t c us)

abbrev Updated (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (src : ℕ) (x : Fin n → ℤ) (us : List (Fin n → ℤ)) :=
  let dst := p.cp (count us) n
  Placed (copyWindow src dst x) replaceText (replaceTicks n) (rowWrites dst n)
    (transferLog true src dst x) (Installed p B t x us)

theorem init_addressable (h : Entry p B t c us u) :
    ∃ out, Correction.Uniform initProgram u (fun Q y j w =>
      j = initTicks n ∧ Initialized p B t c us Q y w) (initTicks n) out := by
  obtain ⟨⟨out, path, post⟩, log⟩ := init_exact h
  have all := place_exact (post := Installed p B t c us) path post log (initLog_length ..)
    (by rw [(ticks _).1]; omega) (fun _ => ⟨0, rfl⟩)
  refine ⟨out, fun s eq live => ?_⟩
  obtain ⟨z, data, hosts⟩ := all s eq live
  exact ⟨z, data, fun Q place => ⟨rfl, hosts Q place⟩⟩

theorem init_placed (h : Entry p B t c us s.mem) (live : s.halted = false)
    (place : At P s.pc (initProgram s.pc)) : ∃ z, Initialized p B t c us P s z := by
  obtain ⟨_, all⟩ := init_addressable h
  obtain ⟨z, _, hosts⟩ := all s rfl live
  exact ⟨z, (hosts P place).2⟩

theorem replace_placed (h : Installed p B t c us s.mem) (r : Replacement p (count us) src x s.mem)
    (live : s.halted = false) (place : At P s.pc (replaceProgram s.pc)) :
    ∃ z, Updated p B t src x us P s z := by
  obtain ⟨⟨_, path, post, _⟩, log⟩ := replace_exact h r
  obtain ⟨z, _, hosts⟩ := place_exact (post := Installed p B t x us) path post log
    (transferLog_length ..) (by rw [(ticks _).2]; omega) (fun _ => ⟨1, rfl⟩) s rfl live
  exact ⟨z, hosts P place⟩

#print axioms place_exact
#print axioms Placed.during
#print axioms init_addressable
#print axioms init_placed
#print axioms replace_placed

end CVPRelease.CorrInit
