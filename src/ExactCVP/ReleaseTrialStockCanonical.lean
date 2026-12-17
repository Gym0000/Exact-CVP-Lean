import ExactCVP.ReleaseTrialStockFrame

/-! # Original and replayed data in trial memory -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open CanonRows (score target zeros nextFree)
open CanonGate (start)

/-- The natural read of an address or counter. For each such port the
stock also specifies the signed word, excluding negative encodings. -/
def atReg (v : Memory) (i : ℕ) := (v i).toNat

theorem atReg_eq {i p : ℕ} (h : v i = (p : ℤ)) : atReg v i = p := by
  rw [atReg,h,Int.toNat_natCast]

theorem Frame.reg (fr : Frame F u v) (i : ℕ) (hi : Live i) : atReg v i = atReg u i :=
  congrArg Int.toNat (fr.port i hi)

theorem Frame.words {p : ℕ} {xs : List ℤ} (fr : Frame F u v) (data : WordsAt u p xs)
    (lo : 265 ≤ p) (hi : p + xs.length ≤ F) : WordsAt v p xs := by
  intro i
  exact (fr.high _ (by omega) (by omega)).trans (data i)

/-- The two multipliers refer to two different rational matrices.
The field block is the exact encoding of the final replay basis. -/
structure Canonical (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (v : Memory) : Prop where
  rank : v 240 = (n:ℤ)
  rows : v 241 = (m:ℤ)
  length : v 242 = ((cvpBits A t).length:ℤ)
  original : v 243 = (Twice.inputDen A t:ℤ)
  placement : ∃ a : FlagLayout.Bases, FlagLayout.Layout (cvpBits A t).length m n a ∧
    v 244 = (a.cols:ℤ) ∧ v 245 = (a.change:ℤ) ∧ v 239 = (start A x a:ℤ) ∧
    v 224 = (CountGate.output A x a:ℤ)
  colsHigh : 265 ≤ atReg v 244
  colsEnd : atReg v 244 + (n*m+m) ≤ atReg v 245
  changeEnd : atReg v 245 + n*n ≤ atReg v 239
  packed : GramRAM.Packed v (atReg v 244) (GramRebase.current A t x n) (GramScale.rhs A t)
  change : TableAt v (atReg v 245) (replay A x n).change
  fields : WordsAt v (atReg v 239) (Input.fields (replay A x n).basis t)
  pointers : CanonRows.Pointers (atReg v 239) m n v
  scale : v 220 = (Twice.inputDen (replay A x n).basis t:ℤ)
  matrix : TableAt v (atReg v 221) (Twice.prepare (replay A x n).basis t t 0).matrix
  target : RowAt v (atReg v 222) (Twice.prepare (replay A x n).basis t t 0).first
  zeros : RowAt v (atReg v 223) (0 : Coeff m)

/-- The high interval ends before the two filtered arrays, both at the
actual entry and after an allocation preserving the old prefix. -/
theorem canonical (h : TrialTable.Ready c A t x us s) (main : Regime.main c n = true)
    (full : LinearIndependent ℚ A.col) (fr : Frame (atReg s.mem 212) s.mem v) :
    Canonical A t x v := by
  obtain ⟨a,f,r,g,limit,low,old⟩ := source h
  let d := start A x a
  obtain ⟨hc,cc,cd⟩ := bases A x g.layout (main_wire main full t)
  have last : nextFree d m n ≤ f := (Nat.le_add_right ..).trans g.room
  have before : f ≤ atReg s.mem 212 := by
    rw [atReg_eq h.image.out.next]
    exact limit.trans ((GridSwitch.nextBound ..).1.trans (Nat.le_add_right ..))
  have reg (j : ℕ) (hj : Original j) : v j = r.mem j :=
    (fr.port j (by unfold Live; unfold Original at hj; omega)).trans (low j hj)
  have mem (j : ℕ) (lo : a.cols ≤ j) (hi : j < f) : v j = r.mem j :=
    (fr.high j (hc.trans lo) (hi.trans_le before)).trans (old j (by omega) hi)
  have cols := (reg 244 (by decide)).trans g.head.cols
  have ch := (reg 245 (by decide)).trans g.head.change
  have fields := (reg 239 (by decide)).trans g.fields
  have move := (reg 224 (by decide)).trans g.movePtr
  have ptr : CanonRows.Pointers d m n v :=
    ⟨(reg 221 (by decide)).trans g.scorePtrs.matrix, (reg 222 (by decide)).trans g.scorePtrs.rhs,
     (reg 223 (by decide)).trans g.scorePtrs.zero,move⟩
  refine ⟨(reg 240 (by decide)).trans g.head.rank, (reg 241 (by decide)).trans g.head.rows,
    (reg 242 (by decide)).trans g.head.length, (reg 243 (by decide)).trans g.head.den,
    ⟨a,g.layout,cols,ch,fields,move⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (reg 220 (by decide)).trans g.scale, ?_, ?_, ?_⟩
  · rw [atReg_eq cols]; exact hc
  · rw [atReg_eq cols,atReg_eq ch]; exact cc
  · rw [atReg_eq ch,atReg_eq fields]; exact cd
  · rw [atReg_eq cols]
    intro i hi j
    have le := Nat.mul_le_mul_right m hi
    exact (mem _ (by omega) (by unfold nextFree zeros target score at last; omega)).trans
      (g.packed i hi j)
  · rw [atReg_eq ch]
    intro i j
    have := Edge.flat_bound i j
    exact (mem _ (by omega) (by unfold nextFree zeros target score at last; omega)).trans
      (g.change i j)
  · rw [atReg_eq fields]
    intro i
    have := i.isLt.trans_eq (Input.fields_length _ _)
    unfold nextFree zeros target score at last
    exact (mem _ (by omega) (by omega)).trans (g.currentWire i)
  · rw [atReg_eq fields]; exact ptr
  · rw [atReg_eq ptr.matrix]
    have data := g.matrix
    rw [g.scorePtrs.matrix,Int.toNat_natCast] at data
    intro i j
    have := Edge.flat_bound i j
    unfold nextFree zeros target at last
    have le : d ≤ score d m n := Nat.le_add_right ..
    exact (mem _ (by omega) (by omega)).trans (data i j)
  · rw [atReg_eq ptr.rhs]
    have data := g.target
    rw [g.scorePtrs.rhs,Int.toNat_natCast] at data
    intro i
    unfold nextFree zeros at last
    have le : d ≤ target d m n := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    exact (mem _ (by omega) (by omega)).trans (data i)
  · rw [atReg_eq ptr.zero]
    have data := g.zeros
    rw [g.scorePtrs.zero,Int.toNat_natCast] at data
    intro i
    unfold nextFree at last
    have le : d ≤ zeros d m n := by unfold zeros target score; omega
    exact (mem _ (by omega) (by omega)).trans (data i)

/-- Consecutive physical blocks use the true field length, including
the two dimension words. -/
theorem Canonical.ends (h : Canonical A t x v) :
    atReg v 239 + (Input.fields (replay A x n).basis t).length = atReg v 221 ∧
    atReg v 221 + m*n = atReg v 222 ∧ atReg v 222 + m = atReg v 223 ∧
    atReg v 223 + m = atReg v 224 := by
  rw [Input.fields_length, atReg_eq h.pointers.matrix,atReg_eq h.pointers.rhs,
    atReg_eq h.pointers.zero,atReg_eq h.pointers.next]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Canonical.score (h : Canonical A t x v) :
    0 < v 220 ∧ 0 < v 243 ∧
    TableAt v (atReg v 221) (ScoreRAM.clearedX (replay A x n).basis t) ∧
    RowAt v (atReg v 222) (ScoreRAM.clearedV (replay A x n).basis t) := by
  have mat := h.matrix
  have rhs := h.target
  simp only [Twice.prepare,Twice.inputDen_eq] at mat rhs
  rw [h.scale,h.original]
  exact ⟨(CacheRAM.wire_den _ _).1,(CacheRAM.wire_den _ _).1,mat,rhs⟩

#print axioms canonical
#print axioms Canonical.ends
#print axioms Canonical.score

end CVPRelease.TrialStock
