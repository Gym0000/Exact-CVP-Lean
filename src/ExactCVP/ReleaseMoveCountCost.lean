import ExactCVP.ReleaseMoveCountPlaced

/-! # Polynomial time, transient word sizes and sparse peak storage -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (WriteBound dest charge tempBits operandBits)
open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open DenomRAM (addrLen addrLen_eq)

variable {P : Program} {x z v : State} {s u : Memory}
  {m n p j : ℕ} {A : Basis m n} {c : Schedule} {log : Log}

/-- Upper bound on the *whole* encoding using just the two dimensions
and the maximum payload width of the signed entries. -/
def fieldBudget (m n g : ℕ) := 2 * (m+n+2*(m*n)*g+(2+2*(m*n)))

theorem magnitude_le {xs : List ℤ} {g : ℕ} (h : GridRAM.widest xs ≤ g) :
    magnitude xs ≤ xs.length*g := by
  induction xs with
  | nil => simp [magnitude]
  | cons z xs ih =>
    change max (bits z) (GridRAM.widest xs) ≤ g at h
    obtain ⟨hz, hx⟩ := max_le_iff.mp h
    change Moves.bits z.natAbs + magnitude xs ≤ (xs.length+1)*g
    rw [Moves.bits_eq, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih hx) hz

theorem fields_le (A : Basis m n) :
    (Spec.svpBits A).length ≤ fieldBudget m n (entryBits A) := by
  have h := magnitude_le (GridRAM.fields_bits A).le
  rw [GridRAM.fields_length] at h
  rw [input_length, total_eq, fieldBudget]
  have := Setup.size_self m
  have := Setup.size_self n
  omega

/-- a and r denote the bit lengths of the base address and the entry PC.
q denotes the bit length of the divisor. -/
def addrBudget (m n a : ℕ) := a+2*(m*n)+3
def tempBudget (m n w q a : ℕ) := 2*(wordBudget m n w q + addrBudget m n a + 2)+1
def timeBudget (m n w q a r : ℕ) :=
  let b := addrBudget m n a + r + 156
  let t := wordBudget m n w q + b + 3
  (1+3*b+t*t)*ticks m n w
def spaceBudget (m n w q a : ℕ) := 30*(9 + tempBudget m n w q a + 1)

/-- Explicit polynomial expansion of the two input-dependent terms
used by all three cost functions. -/
theorem polynomials (m n w q : ℕ) :
    let D := 1+m*(2+n*w)
    let M := D+n+(2+n+(m+w))
    let N := 2*n*M
    let U := m+6*n+w+2*(m*n)+n*w+M+(N+1)+2*(M+1+(2*n+1)*N)+10
    let H := n*(w+U+2)
    wordBudget m n w q = 4*U+6*H+132*n+q+100 ∧
    ticks m n w = 2*(m*n)*(7*w+30)+7*m+799*n+13*H+100 := by
  intro D M N U H
  refine ⟨rfl, ?_⟩
  change 8 + (5 + (2*(m*n)*(7*w+30)+3)) +
    (7*m+7*n+20+(26+(13*H+792*n+38))) = _
  omega

theorem tick_mono {w w' : ℕ} (le : w ≤ w') : ticks m n w ≤ ticks m n w' := by
  have ub : uBound m n w ≤ uBound m n w' := GridRAM.word_mono le
  unfold ticks scanTicks arithmeticTicks hBound
  gcongr

theorem budgets {w w' : ℕ} (m n p pc q : ℕ) (le : w ≤ w') :
    let b := wordBudget m n w q
    let a := addrLen p
    tempBits (dest m n p) b ≤ tempBudget m n w' q a ∧
    charge (dest m n p) (pc+155) b (ticks m n w) ≤ timeBudget m n w' q a (addrLen pc) := by
  intro b a
  have ub : uBound m n w ≤ uBound m n w' := GridRAM.word_mono le
  have word : b ≤ wordBudget m n w' q := by
    dsimp only [b, wordBudget, hBound]
    gcongr
  have addr : addrLen (dest m n p) ≤ addrBudget m n a := by
    unfold dest addrBudget
    rw [Nat.add_assoc]
    exact (GridRAM.addr_plus p (2+2*(m*n))).trans (by dsimp only [a]; omega)
  have pcBound : addrLen (max (dest m n p) (pc+155)) ≤ addrBudget m n a + addrLen pc + 156 := by
    have := GridRAM.addr_max (dest m n p) (pc+155)
    have := GridRAM.addr_plus pc 155
    omega
  have tick := tick_mono (m := m) (n := n) le
  constructor
  · unfold tempBits operandBits tempBudget
    omega
  · dsimp only [charge, timeBudget]
    gcongr

theorem space_of_writes {k b : ℕ} (frame : WritePrefix P x k writes)
    (bound : WriteBound P x k b) (le : j ≤ k) (hv : v ∈ (run P j x).support) :
    space v.mem ≤ space x.mem + 30*(9+b+1) := by
  have cap : ∀ a ∈ writes, a ≤ 256 := by
    intro a ha
    rw [mem_writes] at ha
    omega
  have sp := DenomRAM.space_frame (frame.frame j le v hv) cap (bound.changed le hv)
  rw [writes_card, show addressBits 256 = 9 by decide +kernel] at sp
  exact sp

theorem peak_of_writes {k b : ℕ} (frame : WritePrefix P x k writes)
    (bound : WriteBound P x k b) (le : j ≤ k) (hv : v ∈ (run P j x).support) :
    v.peak ≤ max x.peak (space x.mem + 30*(9+b+1)) := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  | succ j ih =>
    have sp := space_of_writes frame bound le hv
    rw [run_add] at hv
    obtain ⟨y,hy,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at hv
    exact (DenomRAM.step_peak hv).trans
      (max_le (ih (Nat.le_of_succ_le le) hy) (sp.trans (le_max_right ..)))

namespace Placed
variable (h : Placed P x z A c p log)
include h

theorem words {w : ℕ} (hw : (Spec.svpBits A).length ≤ w) :
    WriteBound P x log.length (tempBudget m n w c.q.size (addrLen p)) := by
  intro a ha y hy i fetch b hit t ht
  exact (h.temps a ha y hy i fetch b hit t ht).trans
    (budgets m n p x.pc c.q.size hw).1

theorem time_at {w : ℕ} (hw : (Spec.svpBits A).length ≤ w)
    (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    v.time ≤ x.time + timeBudget m n w c.q.size (addrLen p) (addrLen x.pc) := by
  obtain ⟨y,hy⟩ := (run P (log.length-j) v).support_nonempty
  have mem : y ∈ (run P log.length x).support := by
    rw [← Nat.add_sub_of_le le, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v,hv,hy⟩
  rw [h.law, PMF.mem_support_pure_iff] at mem
  subst y
  exact (FasterSVP.RAM.run_time_mono _ _ _ _ hy).trans (h.time.trans
    (Nat.add_le_add_left (budgets m n p x.pc c.q.size hw).2 _))

theorem space_at {w : ℕ} (hw : (Spec.svpBits A).length ≤ w)
    (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    space v.mem ≤ space x.mem + spaceBudget m n w c.q.size (addrLen p) :=
  space_of_writes h.frame (h.words hw) le hv

theorem peak_at {w : ℕ} (hw : (Spec.svpBits A).length ≤ w)
    (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    v.peak ≤ max x.peak (space x.mem + spaceBudget m n w c.q.size (addrLen p)) :=
  peak_of_writes h.frame (h.words hw) le hv

theorem polynomial :
    let w := fieldBudget m n (entryBits A)
    let a := addrLen p
    let q := c.q.size
    log.length ≤ ticks m n w ∧ WriteBound P x log.length (tempBudget m n w q a) ∧
      z.time ≤ x.time + timeBudget m n w q a (addrLen x.pc) ∧
      z.peak ≤ max x.peak (space x.mem + spaceBudget m n w q a) :=
  ⟨h.cert.duration.trans (tick_mono (fields_le A)), h.words (fields_le A),
    h.time_at (fields_le A) le_rfl h.member, h.peak_at (fields_le A) le_rfl h.member⟩

end Placed

#print axioms fieldBudget
#print axioms timeBudget
#print axioms spaceBudget
#print axioms polynomials
#print axioms Placed.polynomial
#print axioms Placed.peak_at

end CVPRelease.MoveCount
