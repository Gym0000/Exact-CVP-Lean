import ExactCVP.ReleaseTurnWinnerEnds

/-!
# Direct entry from memory with no supplied bit bounds

The maxima are computed only in the statement of the price. There is no
RAM pass over the incumbent row and no read of a missing row.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory Program State bits)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open ScoreFold (Reply Row value)
open Edge (RowAt TableAt Fits FitsTable rowView)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (key)

variable {m n p q F w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {v : Memory}
  {s : State} {P : Program} {z : Row n} {old : Reply n}

def rowBits (y : Coeff n) := Finset.univ.sup (fun j => bits (y j))

def dataBits (B : Basis m n) (t : Fin m → ℚ) :=
  max (Finset.univ.sup (fun i => rowBits (clearedX B t i))) (rowBits (clearedV B t))

def actualWidth (B : Basis m n) (t : Fin m → ℚ) (old : Reply n) (z : Row n) :=
  max (dataBits B t) (max (rowBits z.2) ((old.map (fun x => rowBits x.2)).getD 0))

theorem rowBits_le {y : Coeff n} : rowBits y ≤ w ↔ Fits w y := by
  simp [rowBits,Finset.sup_le_iff, Fits]

theorem dataBits_le :
    dataBits B t ≤ w ↔ FitsTable w (clearedX B t) ∧ Fits w (clearedV B t) := by
  simp [dataBits,max_le_iff,Finset.sup_le_iff,rowBits_le,FitsTable]

theorem actualWidth_le :
    actualWidth B t old z ≤ w ↔ FitsTable w (clearedX B t) ∧ Fits w (clearedV B t) ∧
      Fits w z.2 ∧ ∀ x, old = some x → Fits w x.2 := by
  cases old <;> simp [actualWidth,max_le_iff,dataBits_le,rowBits_le,and_assoc]

/-- The same maxima can be bounded by the original input length and
a common coefficient bound, whenever those are available. -/
theorem actualWidth_wire {k : ℕ} (cand : Fits k z.2)
    (prev : ∀ x, old = some x → Fits k x.2) :
    actualWidth B t old z ≤ ScoreRAM.wireWidth B t k := by
  obtain ⟨hx,hv⟩ := ScoreRAM.cleared_bits B t k
  exact actualWidth_le.mpr ⟨hx,hv,fun i => (cand i).trans (le_max_right ..),
    fun x e i => (prev x e i).trans (le_max_right ..)⟩

def incoming (n : ℕ) (v : Memory) : Row n := ((v 217).toNat,rowView v (v 217).toNat n)

/-- No logical candidate, past list, or incumbent address is required.
The entry key is checked only for an active row. -/
structure Physical (F p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (v : Memory) : Prop where
  rows : v 165 = (m : ℤ)
  cols : v 166 = (n : ℤ)
  matrix : v 167 = (p : ℤ)
  target : v 168 = (q : ℤ)
  xHigh : 265 ≤ p
  vHigh : 265 ≤ q
  xEnd : p+m*n ≤ F
  vEnd : q+m ≤ F
  xs : TableAt v p (clearedX B t)
  vs : RowAt v q (clearedV B t)
  newHigh : 265 ≤ v 217
  newEnd : (v 217).toNat+n ≤ F
  free : v 225 = (F : ℤ)
  cache : (v 169 = 0 ∧ v 170 = 0 ∧ v 171 = 0) ∨
    (v 169 = 1 ∧ 265 ≤ v 170 ∧ (v 170).toNat+n ≤ F ∧
      v 171 = key B t (rowView v (v 170).toNat n))

theorem Physical.view (h : Physical F p q B t v) :
    let w := actualWidth B t (read n v) (incoming n v)
    Args F w p q B t (incoming n v) v ∧ Incumbent F w B t (read n v) v := by
  intro w
  obtain ⟨hx,hv,hz,prev⟩ := (actualWidth_le (B := B) (t := t) (old := read n v)
    (z := incoming n v) (w := w)).mp le_rfl
  have := h.newHigh
  refine ⟨⟨⟨h.xHigh,h.vHigh,h.xEnd,h.vEnd,h.rows,h.cols,h.matrix,h.target,h.xs,h.vs,hx,hv⟩,
    by unfold incoming; dsimp; omega,⟨by unfold incoming; dsimp; omega,h.newEnd,fun _ => rfl,hz⟩,
    h.free⟩,?_⟩
  rcases h.cache with ⟨tag,r,k⟩ | ⟨on,low,fit,val⟩
  · rw [read,ScoreFold.decode,ite_eq_right (by omega)]
    exact .empty tag r k
  · have eq : read n v = some ((v 170).toNat,rowView v (v 170).toNat n) := by
      rw [read,ScoreFold.decode,ite_eq_left (by omega)]
    rw [eq]
    exact .present on (by dsimp; omega) val
      ⟨by dsimp; omega,fit,fun _ => rfl,prev _ eq⟩

/-- Everything except placement, liveness and the canonical instance
is supplied by the physical register and array convention. -/
theorem from_memory (h : Physical F p q B t s.mem) (live : s.halted = false)
    (here : At P s.pc (code s.pc)) :
    let old := read n s.mem
    let z := incoming n s.mem
    let w := actualWidth B t old z
    let d := bits (s.mem 220)
    ∃ b, Paid F (s.pc+63) w d m n P s b (ticks m old z) (accesses p q B t old z) ∧
      FlagImage.Local P s b (fee F (s.pc+63) w d m n) ∧
      Post F w p q B t old z s.mem b.mem ∧
      Invariant F w B t (OnlineLimit.improve B t (value old) (some z.2)) b.mem ∧
      b.time ≤ s.time + 600*(m+n+w+d+(max F (s.pc+63)).size+2)^4 := by
  intro old z w d
  obtain ⟨args,prev⟩ := h.view
  obtain ⟨b,paid,mv,out⟩ := placed_here args prev live here
  exact ⟨b,paid,mv,out,out.invariant,mv.time.trans (Nat.add_le_add_left (fee_polynomial ..) _)⟩

#print axioms actualWidth_le
#print axioms actualWidth_wire
#print axioms Physical.view
#print axioms from_memory

end CVPRelease.TurnWinner
