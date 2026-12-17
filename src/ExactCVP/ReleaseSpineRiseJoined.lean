import ExactCVP.ReleaseSpineRiseHandoff

/-! # One placement of the producer and consumer with a live fall-through -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open WindowStep (Input inputBits)

variable {m a : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {C : Cache n} {mid : State}

def joined : Text := .seq SpineRAM.text loop
def joinedProgram (pc : ℕ) : Program := fragment ctl (lowered joined) pc

theorem joined_size : (lowered joined).size = 305 :=
  congrArg₂ Nat.add SpineRAM.text_size loop_size

theorem joined_length (pc : ℕ) : (joinedProgram pc).length = 305 := by
  rw [joinedProgram,LinftySVP.Algorithm.Structured.fragment_length,joined_size]

theorem joined_clean : coinFree (lowered joined) = true := by
  change coinFree (lowered SpineRAM.text) && coinFree (lowered loop) = true
  rw [SpineRAM.clean,clean.2]; rfl

def common (V W : Window) : Window := ⟨258,max V.hi W.hi,max V.width W.width,by decide⟩

theorem lift_trace {V : Window} {E : Finset ℕ} (tr : Trace W E x u v k)
    (high : W.hi ≤ V.hi) (wide : W.width ≤ V.width) : Trace V E x u v k := by
  refine ⟨?_,tr.frame,tr.writes⟩
  intro s hs
  obtain ⟨z,mem,pc,live,go⟩ := tr.steps s hs
  refine ⟨z,mem,pc,live,?_⟩
  intro P on site L lim
  have span := go P on site L lim
  have addr : addressBits (max W.hi L) ≤ addressBits (max V.hi L) :=
    Nat.size_le_size (max_le_max high le_rfl)
  have env : (W.env L).width ≤ (V.env L).width :=
    Nat.add_le_add_right (Nat.add_le_add wide addr) _
  refine ⟨span.run,span.prefix.mono high env,span.time.trans (Nat.add_le_add_left ?_ _)⟩
  rw [← ReverseRAM.charge_unit,← ReverseRAM.charge_unit]
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add wide addr) 3) 2)) le_rfl

def jointWindow (a d : ℕ) (C : Cache n) (p : Fraction) :=
  common (SpineRAM.workspace a d C p) (window d n (fieldBudget C p))

def jointWrites (d len : ℕ) := SpineRAM.writes d len ∪ writes

def jointFuel (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction) :=
  SpineRAM.fuel sq s C p + fuel (plan sq s n) (plan sq s n).length

structure Joined (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction)
    (P : Program) (entry mid z : State) (L : ℕ) : Prop where
  down : SpineRAM.Placed a d sq s C p P entry mid L
  up : Chain d (fieldBudget C p) sq p (plan sq s n) (plan sq s n).length P mid z L

theorem Joined.trace (h : Joined a d sq s C p P entry mid z L) :
    Trace (jointWindow a d C p) (jointWrites d (plan sq s n).length)
      joined entry.mem z.mem (jointFuel sq s C p) := by
  have first := lift_trace (V := jointWindow a d C p) h.down.proof.path
    (le_max_left ..) (le_max_left ..)
  have last := lift_trace (V := jointWindow a d C p) h.up.placed.path.toTrace
    (le_max_right ..) (le_max_right ..)
  exact (first.mono Finset.subset_union_left).seq (last.mono Finset.subset_union_right)

theorem Joined.runs (h : Joined a d sq s C p P entry mid z L) :
    let fs := plan sq s n
    let F := inputBits C p
    Runs (jointWindow a d C p) joined entry.mem (SpineRAM.steps n F + loopBound n)
      (jointWrites d fs.length)
      (fun v => Result d p fs 0 (Spine.length_plan sq s n).1 v ∧ CacheRAM.Materialized a C v) := by
  intro fs F
  have tr := h.trace
  have mat := SpineRAM.cache_keep h.down.proof.output.cache
    (v := z.mem) (fun r lo _ => preserved h.up.placed.exec.frame r
      (.inl (h.down.layout.high.trans lo)))
  exact ⟨z.mem,_,tr.steps,Nat.add_le_add h.down.count h.up.placed.exec.count,
    ⟨h.up.finish (Spine.length_plan ..).1,mat⟩,tr.frame,tr.writes⟩

theorem Joined.run (h : Joined a d sq s C p P entry mid z L) :
    LinftySVP.Algorithm.run P (jointFuel sq s C p) entry = PMF.pure z ∧
    z.pc = entry.pc+305 ∧ z.halted = false :=
  ⟨SpineRAM.join_run h.down.span.run h.up.placed.exec.span.run,
    by rw [h.up.placed.exec.pc,loop_size,h.down.pc],h.up.placed.exec.live⟩

theorem Joined.time (h : Joined a d sq s C p P entry mid z L) :
    let F := inputBits C p
    z.time ≤ entry.time + SpineRAM.polynomial n n.size F (SpineRAM.address a d n L) +
      polynomial n n.size F (address d n L) := by
  intro F
  rw [← SpineRAM.polynomial_eq,← polynomial_eq]
  exact h.up.placed.time.trans (Nat.add_le_add_right h.down.time _)

/-- A fixed 305-instruction program, containing the original descent
unchanged and exactly one copy of the backward step. -/
theorem joined_placed (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (lay : SpineRAM.Layout a d n) (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (input : Input a 0 (cache D X y) p entry.mem) (ptr : entry.mem 217 = (d : ℤ))
    (live : entry.halted = false) (code : At P entry.pc (joinedProgram entry.pc))
    (lim : entry.pc+305 ≤ L) :
    ∃ mid z, Joined a d (gsLengthSq A) s (cache D X y) p P entry mid z L := by
  obtain ⟨mid,_,go⟩ := SpineRAM.placed rep full lay pos val input ptr live
  have down := go P code.first L (by omega)
  have site : At P mid.pc (loopProgram mid.pc) := by rw [down.pc]; exact code.second
  obtain ⟨z,_,back⟩ := from_placed hn down
  exact ⟨mid,z,down,back P site L (by rw [down.pc]; omega)⟩

/-- Every prefix of the reader still has the full cache and array.
High preservation is measured from the actual descent return. -/
theorem Joined.resident (h : Joined a d sq s C p P entry mid z L)
    (hj : j ≤ fuel (plan sq s n) (plan sq s n).length)
    (he : e ∈ (LinftySVP.Algorithm.run P j mid).support) :
    CacheRAM.Materialized a C e.mem ∧ Stored e.mem d p (plan sq s n) ∧
    e.mem 205 = (n : ℤ) ∧ e.mem 210 = (a : ℤ) ∧
    (∀ r, 257 ≤ r → e.mem r = mid.mem r) ∧
    (∀ r, 140 ≤ r → r ≤ 169 → e.mem r = mid.mem r) := by
  have frame := (h.up.placed.resources hj he).frame
  have out := h.down.proof.output
  exact ⟨SpineRAM.cache_keep out.cache (fun r lo _ =>
    preserved frame r (.inl (h.down.layout.high.trans lo))),
    keep_rows h.up.high out.rows frame,(frame 205 (by decide)).trans out.rank,
    (frame 210 (by decide)).trans out.base,fun r l => preserved frame r (.inl l),
    fun r l u => preserved frame r (.inr (.inl ⟨l,u⟩))⟩

#print axioms joined
#print axioms joinedProgram
#print axioms jointFuel
#print axioms Joined.runs
#print axioms Joined.time
#print axioms joined_placed
#print axioms Joined.resident

end CVPRelease.SpineRise
