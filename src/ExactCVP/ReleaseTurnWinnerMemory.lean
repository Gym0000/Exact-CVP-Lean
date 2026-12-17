import ExactCVP.ReleaseTurnWinnerCode

/-! # The persistent cache and read-only data owned by the outer caller -/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open Spec (Basis Coeff)
open Edge (Fits FitsTable RowAt TableAt rowView)
open ScoreRAM (clearedX clearedV scoreWidth score_bits)
open ScoreFold (Reply Row value advance flag)
open GroupWinner (Resident)
open CVPBase.Distance (key)

variable {m n F G w w' p q : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {old : Reply n} {x z : Row n} {a : Option (Coeff n)} {y : Coeff n}

def pointer (old : Reply n) : ℕ := (old.map Prod.fst).getD 0
def cached (B : Basis m n) (t : Fin m → ℚ) (old : Reply n) : ℤ :=
  (old.map (fun r => key B t r.2)).getD 0

/-- A present occurrence owns its address, its physical coefficients, and
the exact integer key for the original cleared instance. -/
structure Incumbent (F w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (old : Reply n)
    (s : Memory) : Prop where
  tag : s 169 = flag old
  ptr : s 170 = (pointer old : ℤ)
  val : s 171 = cached B t old
  row : ∀ x, old = some x → Resident F w s x

def read (n : ℕ) (s : Memory) := ScoreFold.decode n s 169 170

def Invariant (F w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a : Option (Coeff n)) (s : Memory) :=
  ∃ old, Incumbent F w B t old s ∧ value old = a

theorem Incumbent.empty (f : s 169 = 0) (r : s 170 = 0) (k : s 171 = 0) :
    Incumbent F w B t none s := ⟨f,r,k,fun _ e => nomatch e⟩

theorem Incumbent.present (f : s 169 = 1) (r : s 170 = (x.1 : ℤ)) (k : s 171 = key B t x.2)
    (row : Resident F w s x) : Incumbent F w B t (some x) s :=
  ⟨f,r,k,fun _ e => Option.some.inj e ▸ row⟩

theorem Incumbent.read_eq (h : Incumbent F w B t old s) : read n s = old := by
  cases old with
  | none => simp [read,ScoreFold.decode,h.tag,flag]
  | some r =>
    have data : rowView s r.1 n = r.2 := funext (h.row r rfl).data
    simp [read,ScoreFold.decode,h.tag,h.ptr,flag,pointer,data]

theorem empty_iff : Invariant F w B t none s ↔ s 169 = 0 ∧ s 170 = 0 ∧ s 171 = 0 := by
  constructor
  · rintro ⟨_ | x,h,e⟩
    · exact ⟨h.tag,h.ptr,h.val⟩
    · contradiction
  · rintro ⟨f,r,k⟩
    exact ⟨none,.empty f r k,rfl⟩

theorem present_iff : Invariant F w B t (some y) s ↔
    ∃ r : ℕ, s 169 = 1 ∧ s 170 = (r : ℤ) ∧ s 171 = key B t y ∧ Resident F w s (r,y) := by
  constructor
  · rintro ⟨_ | ⟨r,v⟩,h,e⟩
    · contradiction
    · change some v = some y at e
      cases e
      exact ⟨r,h.tag,h.ptr,h.val,h.row _ rfl⟩
  · rintro ⟨r,f,ptr,k,row⟩
    exact ⟨some (r,y),.present f ptr k row,rfl⟩

theorem Invariant.absent (h : Invariant F w B t a s) :
    a = none ↔ s 169 = 0 ∧ s 170 = 0 ∧ s 171 = 0 := by
  cases a with
  | none => exact iff_of_true rfl (empty_iff.mp h)
  | some y =>
    obtain ⟨_,on,_⟩ := present_iff.mp h
    simp [on]

theorem Invariant.read_eq (h : Invariant F w B t a s) : value (read n s) = a := by
  obtain ⟨_,inc,rfl⟩ := h
  rw [inc.read_eq]

/-- The next trial may extend high memory and use a larger width.
Only the earlier resident region and three cache registers must agree. -/
theorem Incumbent.keep (h : Incumbent F w B t old s)
    (larger : F ≤ G) (wider : w ≤ w') (same : ∀ i, 265 ≤ i → i < F → u i = s i)
    (tag : u 169 = s 169) (ptr : u 170 = s 170) (val : u 171 = s 171) :
    Incumbent G w' B t old u :=
  ⟨tag.trans h.tag,ptr.trans h.ptr,val.trans h.val,
    fun _ e => (h.row _ e).keep larger wider same⟩

theorem Invariant.keep (h : Invariant F w B t a s)
    (larger : F ≤ G) (wider : w ≤ w') (same : ∀ i, 265 ≤ i → i < F → u i = s i)
    (tag : u 169 = s 169) (ptr : u 170 = s 170) (val : u 171 = s 171) :
    Invariant G w' B t a u := by
  obtain ⟨o,inc,eq⟩ := h
  exact ⟨o,inc.keep larger wider same tag ptr val,eq⟩

theorem preserve_row (h : Resident F w s x) (fr : SameOutside writes s u) :
    Resident F w u x := h.keep le_rfl le_rfl (fun i lo _ => high fr i (by omega))

/-- Read-only arrays can overlap one another and either coefficient row. -/
structure Data (F w p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  xHigh : 265 ≤ p
  vHigh : 265 ≤ q
  xEnd : p + m*n ≤ F
  vEnd : q + m ≤ F
  rows : s 165 = (m : ℤ)
  cols : s 166 = (n : ℤ)
  matrix : s 167 = (p : ℤ)
  target : s 168 = (q : ℤ)
  xs : TableAt s p (clearedX B t)
  vs : RowAt s q (clearedV B t)
  hx : FitsTable w (clearedX B t)
  hv : Fits w (clearedV B t)

theorem Data.room (h : Data F w p q B t s) : 256 < F := by
  have := h.vHigh
  have := h.vEnd
  omega

theorem Data.frame (h : Data F w p q B t s) (fr : SameOutside writes s u) :
    Data F w p q B t u := by
  have := h.xHigh
  have := h.vHigh
  exact ⟨h.xHigh,h.vHigh,h.xEnd,h.vEnd,
    (fr 165 (by decide)).trans h.rows,(fr 166 (by decide)).trans h.cols,
    (fr 167 (by decide)).trans h.matrix,(fr 168 (by decide)).trans h.target,
    fun i j => (high fr _ (by omega)).trans (h.xs i j),
    fun i => (high fr _ (by omega)).trans (h.vs i),h.hx,h.hv⟩

/-- Entry after the trial and caller recovery. No condition is imposed
on the previous 212, 215, 209, or any of the scorer's private registers. -/
structure Args (F w p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (z : Row n)
    (s : Memory) : Prop where
  data : Data F w p q B t s
  ptr : s 217 = (z.1 : ℤ)
  row : Resident F w s z
  free : s 225 = (F : ℤ)

theorem selected (h : Incumbent F w B t old s) (row : Resident F w s z) :
    ∃ x, advance B t old (some z) = some x ∧ Resident F w s x ∧
      (old = some x ∨ x = z) := by
  cases old with
  | none => exact ⟨z,rfl,row,.inr rfl⟩
  | some x =>
    rcases ScoreFold.advance_source B t (some x) (some z) with keep | take
    · exact ⟨x,keep,h.row x rfl,.inl rfl⟩
    · exact ⟨z,take,row,.inr rfl⟩

#print axioms Incumbent.read_eq
#print axioms empty_iff
#print axioms present_iff
#print axioms Invariant.absent
#print axioms Invariant.keep
#print axioms Data.frame
#print axioms selected

end CVPRelease.TurnWinner
