import ExactCVP.ReleaseGroupWinnerCode

/-! # Resident coefficients and the persistent group registers -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open Spec (Basis Coeff)
open Edge (Fits FitsTable RowAt TableAt rowView)
open ScoreRAM (clearedX clearedV scoreWidth score_bits)
open ScoreFold (Row Reply value advance flag)
open CVPBase.Distance (key)

variable {m n F G w w' p q j i v : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {old : Reply n} {x z : Row n} {c : Schedule}

/-- The exclusive bound permits the endpoint itself for a row of length zero. -/
structure Resident (F w : ℕ) (s : Memory) (x : Row n) : Prop where
  high : 265 ≤ x.1
  finish : x.1 + n ≤ F
  data : RowAt s x.1 x.2
  fit : Fits w x.2

theorem Resident.located {W : Window} (h : Resident F w s x) (e : W.hi = F) :
    ScoreFold.Located W s x :=
  ⟨le_trans (by decide : 258 ≤ 265) h.high, e.symm ▸ h.finish, h.data⟩

theorem Resident.keep (h : Resident F w s x) (larger : F ≤ G) (wider : w ≤ w')
    (same : ∀ a, 265 ≤ a → a < F → u a = s a) : Resident G w' u x := by
  have := h.high
  have := h.finish
  exact ⟨h.high, h.finish.trans larger, fun k =>
    (same _ (by omega) (by omega)).trans (h.data k), fun k => (h.fit k).trans wider⟩

theorem Resident.frame (h : Resident F w s x) (fr : SameOutside writes s u) :
    Resident F w u x :=
  h.keep le_rfl le_rfl (fun a ha _ => GroupWinner.high fr a (by omega))

/-- The caller copies all three words even when empty. In particular an
absent incumbent has no unbounded payload. -/
def Incumbent (F w : ℕ) (B : Basis m n) (t : Fin m → ℚ) : Reply n → Memory → Prop
  | none, s => s 183 = 0 ∧ s 184 = 0 ∧ s 185 = 0
  | some x, s => s 183 = 1 ∧ s 184 = (x.1 : ℤ) ∧ s 185 = key B t x.2 ∧ Resident F w s x

/-- Physical decoding retains the address, even for equal coefficient vectors. -/
def read (n : ℕ) (s : Memory) : Reply n := ScoreFold.decode n s 183 184

theorem Incumbent.read_eq (h : Incumbent F w B t old s) : read n s = old := by
  cases old with
  | none =>
    have zero : s 183 = 0 := h.1
    simp [read, ScoreFold.decode, zero]
  | some x =>
    obtain ⟨on,ptr,_,row⟩ := h
    have data : rowView s x.1 n = x.2 := funext row.data
    simp [read, ScoreFold.decode, on, ptr, data]

/-- Reuse the cache after filling only the next portion of high memory. -/
theorem Incumbent.keep (h : Incumbent F w B t old s) (larger : F ≤ G) (wider : w ≤ w')
    (same : ∀ a, 265 ≤ a → a < F → u a = s a)
    (tag : u 183 = s 183) (ptr : u 184 = s 184) (val : u 185 = s 185) :
    Incumbent G w' B t old u := by
  cases old with
  | none => exact ⟨tag.trans h.1, ptr.trans h.2.1, val.trans h.2.2⟩
  | some x =>
    obtain ⟨on,r,k,row⟩ := h
    exact ⟨tag.trans on, ptr.trans r, val.trans k, row.keep larger wider same⟩

/-- Loop invariant indexed by the algorithm's optional coefficient vector.
The witness for its address is local to the machine proof. -/
def Invariant (F w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a : Option (Coeff n)) (s : Memory) :=
  ∃ old, Incumbent F w B t old s ∧ value old = a

theorem empty_iff : Invariant F w B t none s ↔ s 183 = 0 ∧ s 184 = 0 ∧ s 185 = 0 := by
  constructor
  · rintro ⟨_ | x,h,e⟩
    · exact h
    · contradiction
  · exact fun h => ⟨none,h,rfl⟩

theorem present_iff {y : Coeff n} : Invariant F w B t (some y) s ↔
    ∃ r : ℕ, s 183 = 1 ∧ s 184 = (r : ℤ) ∧ s 185 = key B t y ∧ Resident F w s (r,y) := by
  constructor
  · rintro ⟨_ | ⟨r,x⟩,h,e⟩
    · contradiction
    · change some x = some y at e
      cases e
      exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨some (r,y),h,rfl⟩

theorem Invariant.keep {a : Option (Coeff n)} (h : Invariant F w B t a s)
    (larger : F ≤ G) (wider : w ≤ w') (same : ∀ b, 265 ≤ b → b < F → u b = s b)
    (tag : u 183 = s 183) (ptr : u 184 = s 184) (val : u 185 = s 185) :
    Invariant G w' B t a u := by
  obtain ⟨o,ok,eq⟩ := h
  exact ⟨o,ok.keep larger wider same tag ptr val,eq⟩

/-- The original cleared instance, with the group loop's physical pointers. -/
structure Data (F w p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  xHigh : 265 ≤ p
  vHigh : 265 ≤ q
  xEnd : p + m*n ≤ F
  vEnd : q + m ≤ F
  rows : s 165 = (m : ℤ)
  cols : s 174 = (n : ℤ)
  matrix : s 181 = (p : ℤ)
  target : s 182 = (q : ℤ)
  xs : TableAt s p (clearedX B t)
  vs : RowAt s q (clearedV B t)
  hx : FitsTable w (clearedX B t)
  hv : Fits w (clearedV B t)

theorem Data.frame (d : Data F w p q B t s) (fr : SameOutside writes s u) :
    Data F w p q B t u := by
  have := d.xHigh
  have := d.vHigh
  exact ⟨d.xHigh,d.vHigh,d.xEnd,d.vEnd,
    (fr 165 (by decide)).trans d.rows, (fr 174 (by decide)).trans d.cols,
    (fr 181 (by decide)).trans d.matrix, (fr 182 (by decide)).trans d.target,
    fun a b => (high fr _ (by omega)).trans (d.xs a b),
    fun a => (high fr _ (by omega)).trans (d.vs a), d.hx, d.hv⟩

theorem Data.room (d : Data F w p q B t s) : 256 < F := by
  have := d.vHigh
  have := d.vEnd
  omega

/-- Only the five control operands and the column count are needed for
the last six instructions. -/
structure Control (c : Schedule) (F n v j left : ℕ) (s : Memory) : Prop where
  free : s 111 = (F : ℤ)
  cols : s 174 = (n : ℤ)
  count : s 178 = (v : ℤ)
  param : s 188 = (c.h : ℤ)
  index : s 172 = (j : ℤ)
  remaining : s 186 = (left : ℤ)

/-- Entry just after a nonempty rectangle. The balance and overwritten
registers have no entry conditions. -/
structure Args (c : Schedule) (F w p q v j i : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (z : Row n) (s : Memory) : Prop where
  data : Data F w p q B t s
  ptr : s 214 = (z.1 : ℤ)
  row : Resident F w s z
  free : s 111 = (F : ℤ)
  count : s 178 = (v : ℤ)
  param : s 188 = (c.h : ℤ)
  index : s 172 = (j : ℤ)
  remaining : s 186 = ((i+1 : ℕ) : ℤ)

theorem Args.control (h : Args c F w p q v j i B t z s) : Control c F n v j (i+1) s :=
  ⟨h.free,h.data.cols,h.count,h.param,h.index,h.remaining⟩

/-- One proof covers the first installation, a strict improvement and
every kind of tie. It carries the coordinate width, beyond the scorer's key bound. -/
theorem selected (h : Incumbent F w B t old s) (row : Resident F w s z) :
    ∃ x, advance B t old (some z) = some x ∧ Resident F w s x ∧
      (old = some x ∨ x = z) ∧
      OnlineLimit.improve B t (value old) (some z.2) = some x.2 := by
  have eq := OnlineLimit.agrees B t old (some z)
  change value (advance B t old (some z)) =
    OnlineLimit.improve B t (value old) (some z.2) at eq
  cases old with
  | none => exact ⟨z,rfl,row,.inr rfl,eq.symm⟩
  | some x =>
    rcases ScoreFold.advance_source B t (some x) (some z) with keep | take
    · rw [keep] at eq
      exact ⟨x,keep,h.2.2.2,.inl rfl,eq.symm⟩
    · rw [take] at eq
      exact ⟨z,take,row,.inr rfl,eq.symm⟩

#print axioms Resident.keep
#print axioms Incumbent.read_eq
#print axioms empty_iff
#print axioms present_iff
#print axioms Invariant.keep
#print axioms Data.frame
#print axioms selected

end CVPRelease.GroupWinner
