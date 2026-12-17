import ExactCVP.ReleaseOriginalCastInput

/-!
# The root reservation and the first free address

Shared weight data and chart data are charged once. The address bound
separates them from both the concatenation reservation and the per-tree
increment selected by the real child-count branch.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (State Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open Spec (Basis)
open SpineLaw (Rows rank)
open ForestLoop (Batch Ready cursor)
open PickScan (Fraction)
open LayerTables (plan reposition)

variable {m n d a f G : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s z u : State} {p : Fraction} {hd : 15*d ≤ n}

/-- Shared storage for any cut and any number of child rows. -/
def shared (m n k N : ℕ) := WeightFrame.allocation m n k N + k*n + 4*k

def base (B : Basis m n) (q : ℚ) (C : Rows (rank B q)) (f : ℕ) :=
  f + shared m n (Projector.step B q n).cut.val C.length

def slots (n d a : ℕ) := ForestInput.count n 4 * Front.cap a d (Regime.pad n)

/-- No pointer enters either branch of the reservation calculation. -/
def perTree (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (a : ℕ)
    (C : Rows (rank B q)) :=
  ForestSwitch.step (args B q d a 0) (basis (widen hd) B) t q (child (widen hd) B q C)

def extra (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ) (q : ℚ)
    (a : ℕ) (C : Rows (rank B q)) :=
  shared m n (Projector.step B q n).cut.val C.length + slots n d a * n +
    ForestInput.count n 4 * perTree hd B t q a C

abbrev chart (h : Room hd B q a f G C p) :=
  plan (args B q d a f) p G (child (widen hd) B q C).length m (cut (widen hd) B q) h

abbrev request (h : Room hd B q a f G C p) :=
  reposition (args B q d a f) (chart h).next

theorem shared_le (m n k N : ℕ) :
    shared m n k N ≤ 2*(n+1)*m + N*(n+5) + k*n + 4*k := by
  have h := (WeightFrame.capacity 0 m n k N).2.1
  rw [WeightFrame.frontier, zero_add, zero_add] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

theorem base_eq (h : Room hd B q a f G C p) : (chart h).next = base B q C f := by
  rw [ChartPack.Plan.next_eq]
  change WeightFrame.frontier f m (width n d) (cut (widen hd) B q)
    (child (widen hd) B q C).length + cut (widen hd) B q * width n d +
    4 * cut (widen hd) B q = _
  rw [child_length, cut_eq, widen hd, WeightFrame.frontier, base, shared,
    Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem base_le (B : Basis m n) (q : ℚ) (C : Rows (rank B q)) (f : ℕ) :
    f ≤ base B q C f := Nat.le_add_right ..

theorem step_eq (h : Room hd B q a f G C p) (t : Fin m → ℚ) :
    ForestSwitch.step (request h) (basis (widen hd) B) t q (child (widen hd) B q C) =
      perTree hd B t q a C := by
  unfold perTree ForestSwitch.step
  dsimp only
  split <;> split
  · rfl
  · exact False.elim (by contradiction)
  · exact False.elim (by contradiction)
  · rfl

theorem start_eq (h : Room hd B q a f G C p) :
    (Batch.fromArgs (request h)).start = base B q C f + slots n d a * n := by
  change (chart h).next + slots n d a * width n d = _
  rw [base_eq, widen hd]

theorem last_eq (h : Room hd B q a f G C p) (t : Fin m → ℚ) :
    (Batch.fromArgs (request h)).last
      (ForestSwitch.step (request h) (basis (widen hd) B) t q (child (widen hd) B q C)) =
      f + extra hd B t q a C := by
  rw [Batch.last, start_eq, step_eq]
  change base B q C f + slots n d a * n + ForestInput.count n 4 * perTree hd B t q a C = _
  simp only [base, extra, Nat.add_assoc]

/-- The postcondition expressed entirely with the original child and roots.
The old-data interval starts at 257, strictly above compiler cell 256. -/
structure Output (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ) (q : ℚ)
    (a f : ℕ) (C : Rows (rank B q)) (s : State) (xs : Rows n) (u : State) : Prop where
  pc : u.pc = s.pc+4078
  live : u.halted = false
  control : AppendRoots.Controller (base B q C f) 0 xs u.mem
  free : u.mem 113 = (cursor u:ℤ)
  clean : Guest.Clean (cursor u) u.mem
  saved : u.mem 148 = s.mem 148
  prior : ∀ i, 257 ≤ i → i < f → u.mem i = s.mem i
  count : u.mem 150 = (C.length:ℤ)
  size : xs.length ≤ slots n d a
  low : base B q C f + slots n d a * n ≤ cursor u
  top : cursor u ≤ f + extra hd B t q a C

/-- At return the only possible differences are the low bank (except
148) and the actually allocated interval starting at the old frontier. -/
def changes (f endp : ℕ) := (Finset.range 257).erase 148 ∪ Finset.Ico f endp

namespace Output
variable {xs : Rows n} (out : Output hd B t q a f C s xs u)
include out

theorem read : AppendRoots.readback n u.mem = xs := out.control.read

theorem registers :
    u.mem 117 = (xs.length:ℤ) ∧ u.mem 118 = (base B q C f:ℤ) ∧ u.mem 119 = 0 ∧
    u.mem 113 = (cursor u:ℤ) ∧ Guest.Clean (u.mem 113).toNat u.mem ∧
    u.mem 148 = s.mem 148 ∧ (∀ i, 257 ≤ i → i < f → u.mem i = s.mem i) :=
  ⟨out.control.stored,out.control.ptr,out.control.remaining,out.free,out.clean,out.saved,out.prior⟩

theorem frame (clean : Guest.Clean f s.mem) :
    SameOutside (changes f (cursor u)) s.mem u.mem := by
  intro i hi
  simp only [changes, Finset.mem_union, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico] at hi
  by_cases h : i = 148
  · exact h.symm ▸ out.saved
  by_cases lt : i < f
  · exact out.prior i (by omega) lt
  exact (out.clean i (by omega)).trans (clean i (by omega)).symm

theorem room :
    (u.mem 118).toNat + (u.mem 117).toNat * n ≤ (u.mem 113).toNat ∧
    (u.mem 113).toNat ≤ f + extra hd B t q a C := by
  rw [out.control.ptr,out.control.stored,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right n out.size) _).trans out.low,out.top⟩

end Output

abbrev Linked (h : Room hd B q a f G C p) (t : Fin m → ℚ) (s z : State) :=
  LayerTables.Handoff (args B q d a f) (columns (widen hd) B t) (rhs B t)
    (Twice.inputDen B t) (cut (widen hd) B q) G (child (widen hd) B q C) p q h s z

abbrev Done (h : Room hd B q a f G C p) (t : Fin m → ℚ) (s : State)
    (xs : Rows (width n d)) (u : State) :=
  u.pc = s.pc + 4078 ∧ ∃ z, Linked h t s z ∧
    Ready (Batch.fromArgs (request h)) z.mem
      (ForestSwitch.step (request h) (basis (widen hd) B) t q (child (widen hd) B q C))
      0 xs u

theorem finish {h : Room hd B q a f G C p} {xs : Rows (width n d)}
    (endAt : Done h t s xs u) :
    Output hd B t q a f C s (roots (widen hd) xs) u := by
  obtain ⟨pc,z,link,ready⟩ := endAt
  obtain ⟨cnt,bank,prior⟩ := link.fixed
  have old : f ≤ (Batch.fromArgs (request h)).base :=
    (base_le B q C f).trans_eq (base_eq h).symm
  refine ⟨pc,ready.live,?_,ready.header.free,ready.clean,?_,?_,?_,?_,?_,?_⟩
  · rw [← base_eq h]
    exact controller (widen hd) ready.control
  · exact (ready.frame.fixed 148 (by decide) (by decide)).trans (bank 148 (.inl rfl))
  · intro i hi lt
    exact (ready.frame.old i hi (lt.trans_le old)).trans (prior i hi lt)
  · exact (ready.frame.fixed 150 (by decide) (by decide)).trans
      (cnt.trans (congrArg Nat.cast (child_length (widen hd) C)))
  · rw [roots_length]
    exact (Nat.le_add_right ..).trans ready.room
  · exact (start_eq h).symm.le.trans ready.low
  · exact ready.upper.trans_eq (last_eq h t)

#print axioms ForestSwitch.step
#print axioms shared
#print axioms perTree
#print axioms extra
#print axioms base_eq
#print axioms step_eq
#print axioms last_eq
#print axioms Output.frame
#print axioms Output.room
#print axioms finish
end CVPRelease.OriginalCast
