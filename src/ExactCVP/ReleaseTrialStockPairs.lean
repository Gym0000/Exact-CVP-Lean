import ExactCVP.ReleaseTrialStockPorts

/-! # Binary bounds for every occurrence in the resident arrays -/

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

open LinftySVP.Algorithm (bits)
open InputBounds (W)

/-- Raw numerator and denominator, with no cancellation of common factors. -/
def PairBits (w : ℕ) (q : Grid.Width) := q.1.size ≤ w ∧ q.2.size ≤ w

theorem accepted_bits (full : LinearIndependent ℚ A.col) (x : Tapes n) (t : Fin m → ℚ)
    (d : ℕ) {q : Grid.Width} (mem : q ∈ GridSwitch.listAt (replay A x n).basis d) :
    PairBits (W (cvpBits A t).length) q := by
  have inp := InputBounds.input full t
  have a := InputBounds.square_fields inp.rows inp.cols (inp.state x n).wire
    (g := q) (List.mem_filter.mp mem).1
  exact ⟨a.1.trans (InputBounds.power_le_W _ (by decide) (by decide)),
    a.2.trans (InputBounds.power_le_W _ (by decide) (by decide))⟩

/-- Both high reads of a physical pair have positive signed values. -/
structure Pair (v : Memory) (p F w : ℕ) : Prop where
  high : 265 ≤ p
  below : p+1 < F
  num : 0 < v p
  den : 0 < v (p+1)
  left : bits (v p) ≤ w
  right : bits (v (p+1)) ≤ w
  raw : PairBits w (TurnTable.pair v p)

theorem pair {p d : ℕ} (full : LinearIndependent ℚ A.col) (x : Tapes n) (t : Fin m → ℚ)
    (rows : NextTurn.Rows v p (GridSwitch.listAt (replay A x n).basis d))
    (lo : 265 ≤ p) (hi : p+2*(GridSwitch.listAt (replay A x n).basis d).length ≤ F)
    {i : ℕ} (lt : i < (GridSwitch.listAt (replay A x n).basis d).length) :
    Pair v (p+2*i) F (width n (cvpBits A t).length) := by
  have data := rows i lt
  have small := accepted_bits full x t d (List.getElem_mem lt)
  have le := (room n (cvpBits A t).length).wire
  have grow : W (cvpBits A t).length ≤ width n (cvpBits A t).length := by omega
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_⟩
  · rw [data.data.1]; exact Int.natCast_pos.mpr data.pos.1
  · rw [data.data.2]; exact Int.natCast_pos.mpr data.pos.2
  · rw [data.data.1]; exact small.1.trans grow
  · rw [data.data.2]; exact small.2.trans grow
  · rw [data.pair_eq]; exact ⟨small.1.trans grow,small.2.trans grow⟩

namespace Stock
variable (h : Stock c A t x us F v)
include h

theorem pairs :
    (∀ i < atReg v 132, Pair v (atReg v 131+2*i) (atReg v 150) (width n (cvpBits A t).length)) ∧
    (∀ j < atReg v 115, Pair v (atReg v 119+2*j) (atReg v 150) (width n (cvpBits A t).length)) := by
  have a := h.tables.arrays.args
  obtain ⟨lo,left,right,_,_⟩ := h.tables.ends
  simp only [atReg_eq a.cold, atReg_eq a.hot, atReg_eq a.hotBase] at left right ⊢
  have high : 265 ≤ upperBase (replay A x n).basis c (atReg v 131) := by omega
  refine ⟨fun _ lt => pair (d := cold c n) h.full x t h.tables.table.cold lo ?_ lt,
    fun _ lt => pair (d := hot c n) h.full x t h.tables.table.hot high right.le lt⟩
  exact left.le.trans ((Nat.le_add_right ..).trans right.le)

/-- Bounds on every signed descriptor word. Zero placeholders in the
fallback and direct requests are included. -/
theorem triple (k : ℕ) (hk : k < atReg v 151) :
    let p := atReg v 150 + 3*k
    let w := width n (cvpBits A t).length
    265 ≤ p ∧ p+2 < F ∧ bits (v p) ≤ w ∧ bits (v (p+1)) ≤ w ∧ bits (v (p+2)) ≤ w := by
  obtain ⟨lo,hi,tag,xw,yw,o⟩ := h.tables.signed hk
  obtain ⟨_,a,b,e,_⟩ := h.tables.ends
  have args := h.tables.arrays.args
  simp only [atReg_eq args.cold,atReg_eq args.hot,atReg_eq args.hotBase] at a b
  have good (j : ℕ) (le : j ≤ F) : bits (j:ℤ) ≤ width n (cvpBits A t).length :=
    (Nat.size_le_size le).trans h.frontier
  dsimp only
  rw [tag,xw,yw]
  refine ⟨lo,hi,good _ ?_,good _ ?_,good _ ?_⟩
  all_goals
    rcases o.valid with ⟨_,_,_⟩ | ⟨_,⟨i,_,_⟩,_⟩ | ⟨_,⟨i,_,_⟩,⟨j,_,_⟩,_⟩ <;> omega

/-- Flat interval view for clients that step over the packed words. -/
theorem array_words (p : ℕ) (hp : atReg v 131 ≤ p) (lt : p < F) :
    bits (v p) ≤ width n (cvpBits A t).length := by
  obtain ⟨_,a,b,e,_⟩ := h.tables.ends
  rcases lt_or_ge p (atReg v 119) with cold | hot
  · let i := (p-atReg v 131)/2
    have r := h.pairs.1 i (by unfold i; omega)
    rcases show p = atReg v 131 + 2*i ∨ p = atReg v 131 + 2*i + 1 by unfold i; omega with l|l
    · rw [l]; exact r.left
    · rw [l]; exact r.right
  rcases lt_or_ge p (atReg v 150) with warm | desc
  · let i := (p-atReg v 119)/2
    have r := h.pairs.2 i (by unfold i; omega)
    rcases show p = atReg v 119 + 2*i ∨ p = atReg v 119 + 2*i + 1 by unfold i; omega with l|l
    · rw [l]; exact r.left
    · rw [l]; exact r.right
  let k := (p-atReg v 150)/3
  obtain ⟨_,_,tag,l,r⟩ := h.triple k (by unfold k; omega)
  rcases show p = atReg v 150 + 3*k ∨ p = atReg v 150 + 3*k + 1 ∨
      p = atReg v 150 + 3*k + 2 by unfold k; omega with i|i|i
  · rw [i]; exact tag
  · rw [i]; exact l
  · rw [i]; exact r

end Stock

#print axioms accepted_bits
#print axioms Stock.pairs
#print axioms Stock.triple
#print axioms Stock.array_words

end CVPRelease.TrialStock
