import ExactCVP.ReleaseGridArgsRun

/-!
# Relocation and charged execution

Both fragments have a fixed register footprint. None of the bounds
requires a global bound on the initial memory. The program counter
contributes its bit length to the instruction price.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open DenomRAM (addrLen addrLen_eq)
open GridRAM (WriteBound)

variable {P : Program} {x z y : State} {s v : Memory} {t : Text} {E : Finset ℕ}
  {b j k l n H o : ℕ} {c : Schedule}

/-- Price of at most k steps of a length-l fragment entered at a pc of p bits. -/
def clock (b l k p : ℕ) :=
  let r := p + l + 10
  (1 + 3*r + (b+r+3)*(b+r+3)) * k

def tempBits (b : ℕ) := 2*(b+11)+1
def extraSpace (cells b : ℕ) := cells * (9 + tempBits b + 1)

theorem clock_bound (pc b l : ℕ) (le : j ≤ k) :
    (window b).unit (pc+l)*j ≤ clock b l k (addrLen pc) := by
  have size : addrLen (max 258 (pc+l)) ≤ addrLen pc + l + 10 := by
    have := GridRAM.addr_max 258 (pc+l)
    have := GridRAM.addr_plus pc l
    have : addrLen 258 = 9 := by decide +kernel
    omega
  rw [GridRAM.charge_eq]
  change GridRAM.charge 258 (pc+l) b j ≤ _
  dsimp only [GridRAM.charge, clock]
  gcongr

/-- The same exit state witnesses the instruction trace, return time, and
all prefix properties. A silent trace consists only of direct instructions. -/
structure Placed (t : Text) (E : Finset ℕ) (b k : ℕ) (P : Program) (x z : State) : Prop where
  path : ExactRun (window b) t x.mem z.mem k E
  pc : z.pc = x.pc + (lowered t).size
  live : z.halted = false
  span : ∀ L, x.pc+(lowered t).size ≤ L → Span (window b) L P x z k
  frame : WritePrefix P x k E
  silent : Chunks.Follows P x (List.replicate k none)
  operands : PrefixBounds P x k 258 (b+11)
  words : WriteBound P x k (tempBits b)

theorem place (path : ExactRun (window b) t s v k E) (reg : GridRAM.Regular t)
    (small : (lowered t).size ≤ 258)
    (test : ∀ pc, (GridRAM.image t pc).all GridRAM.direct = true)
    (hm : x.mem = s) (live : x.halted = false) (here : At P x.pc (GridRAM.image t x.pc)) :
    ∃ z, z.mem = v ∧ Placed t E b k P x z := by
  subst s
  obtain ⟨z, hz, pc, running, spans⟩ := path.steps x rfl
  have widthEq : ((window b).env (lowered t).size).width = b+11 := by
    rw [Window.env, show (window b).hi = 258 from rfl, max_eq_left small,
      show addressBits 258 = 9 by decide +kernel]
    change b+9+2 = b+11
    omega
  have seen := GridRAM.silent path.steps test P x rfl live here
  refine ⟨z, hz, hz.symm ▸ path, pc, running live, spans P live here,
    path.writes P x rfl live here, seen, ?_, ?_⟩
  · rw [← widthEq]
    exact reg.operands path.steps live here
  · have trace : Steps (window b) t x.mem v (List.replicate k (none : Option Chunks.Access)).length :=
      by rw [List.length_replicate]; exact path.steps
    have noneSeen : (List.replicate k (none : Option Chunks.Access)).filterMap id = [] := by
      clear trace seen path pc spans
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    have bound := reg.write_bound trace live here seen (by rw [noneSeen]; simp)
    rw [List.length_replicate, widthEq] at bound
    exact bound

namespace Placed
variable (h : Placed t E b k P x z)
include h

theorem law : run P k x = PMF.pure z := (h.span _ le_rfl).run

theorem member : z ∈ (run P k x).support := by rw [h.law]; simp

theorem resume (fuel : ℕ) : run P (k+fuel) x = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

theorem time (len : (lowered t).size = l) {K : ℕ} (le : k ≤ K) :
    z.time ≤ x.time + clock b l K (addrLen x.pc) := by
  subst l
  exact (h.span _ le_rfl).time.trans (Nat.add_le_add_left (clock_bound _ _ _ le) _)

theorem time_at (len : (lowered t).size = l) {K : ℕ} (cap : k ≤ K)
    (le : j ≤ k) (hy : y ∈ (run P j x).support) :
    y.time ≤ x.time + clock b l K (addrLen x.pc) := by
  obtain ⟨w,hw⟩ := (run P (k-j) y).support_nonempty
  have mem : w ∈ (run P k x).support := by
    rw [← Nat.add_sub_of_le le, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨y,hy,hw⟩
  rw [h.law, PMF.mem_support_pure_iff] at mem
  subst w
  exact (FasterSVP.RAM.run_time_mono _ _ _ _ hw).trans (h.time len cap)

theorem prefix_at (le : j ≤ k) (hy : y ∈ (run P j x).support) :
    y.halted = false ∧ SameOutside E x.mem y.mem ∧
      ∀ a, y.mem a = x.mem a ∨ bits (y.mem a) ≤ tempBits b :=
  ⟨GridRAM.live_prefix h.law h.live le hy, h.frame.frame j le y hy, h.words.changed le hy⟩

theorem space_at (low : ∀ a ∈ E, a ≤ 256) (le : j ≤ k) (hy : y ∈ (run P j x).support) :
    space y.mem ≤ space x.mem + extraSpace E.card b := by
  have f := h.prefix_at le hy
  have bound := DenomRAM.space_frame f.2.1 low f.2.2
  rw [show addressBits 256 = 9 by decide +kernel] at bound
  exact bound

theorem peak_at (low : ∀ a ∈ E, a ≤ 256) (le : j ≤ k) (hy : y ∈ (run P j x).support) :
    y.peak ≤ max x.peak (space x.mem + extraSpace E.card b) := by
  induction j generalizing y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact le_max_left ..
  | succ j ih =>
    have sp := h.space_at low le hy
    rw [run_add] at hy
    obtain ⟨u,hu,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    rw [run_one] at hy
    exact (DenomRAM.step_peak hy).trans
      (max_le (ih (Nat.le_of_succ_le le) hu) (sp.trans (le_max_right ..)))

end Placed

def timeBudget (n H qBits pcBits : ℕ) :=
  clock (width n H qBits) 40 (32+665*n) pcBits

theorem time_formula (n H qBits pcBits : ℕ) :
    let r := pcBits + 50
    let w := 4*H + 132*n + qBits + 100 + r + 3
    timeBudget n H qBits pcBits = (1+3*r+w*w)*(32+665*n) := rfl

theorem low_writes (a : ℕ) (ha : a ∈ writes) : a ≤ 256 := by
  rw [mem_writes] at ha
  omega

theorem writes_card : writes.card = 12 := by decide +kernel

/-- A live caller needs no halt instruction, scratch contract or continuation. -/
theorem placed_run (h : Input c n H o x.mem)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, Placed text writes (width n H c.q.size) (ticks c n) P x z ∧
      Result c n H o z.mem ∧ run P (ticks c n) x = PMF.pure z ∧
      z.pc = x.pc+40 ∧ z.halted = false ∧
      z.time ≤ x.time + timeBudget n H c.q.size (addrLen x.pc) ∧
      z.peak ≤ max x.peak (space x.mem + extraSpace 12 (width n H c.q.size)) ∧
      ∀ fuel, run P (ticks c n+fuel) x = run P fuel z := by
  obtain ⟨v, path, out⟩ := execution h
  obtain ⟨z, hz, call⟩ := place path regular (by rw [text_size]; decide) direct rfl live here
  refine ⟨z, call, hz.symm ▸ out, call.law, ?_, call.live, call.time text_size (ticks_le c n),
    ?_, call.resume⟩
  · rw [call.pc, text_size]
  · rw [← writes_card]
    exact call.peak_at low_writes le_rfl call.member

#print axioms clock
#print axioms timeBudget
#print axioms place
#print axioms Placed.time_at
#print axioms Placed.peak_at
#print axioms placed_run

end CVPRelease.GridArgs
