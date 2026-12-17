import ExactCVP.ReleaseFinishRatePrice
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseMovesBudget

/-! # Executable envelope from the original fields -/

namespace CVPRelease.FinishRate

open CorrSpace (Plan)
open Spec (Basis Coeff cvpBits)
open LinftySVP.Algorithm (bits)

variable {m n pc a d u v w : ℕ} {p : Plan} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ}

/-- Largest magnitude length in one array. Empty lists and empty
coordinates both give zero. This scan is only for evaluating the bound. -/
def rowWidth (ys : List (Coeff n)) : ℕ :=
  ys.foldr (fun y r => Nat.max ((List.ofFn fun i => Moves.bits (y i).natAbs).foldr Nat.max 0) r) 0

theorem fold_max_le (ns : List ℕ) : ns.foldr Nat.max 0 ≤ w ↔ ∀ i ∈ ns, i ≤ w := by
  induction ns with
  | nil => simp
  | cons i ns ih => simp only [List.foldr_cons, Nat.max_le, ih, List.forall_mem_cons]

theorem rowWidth_le : rowWidth raw ≤ w ↔ ∀ y ∈ raw, ∀ i, bits (y i) ≤ w := by
  induction raw with
  | nil => simp [rowWidth]
  | cons y ys ih =>
    simp only [rowWidth, List.foldr_cons, Nat.max_le, fold_max_le, List.forall_mem_cons,
      List.mem_ofFn, Moves.bits_eq] at ih ⊢
    rw [ih]
    exact and_congr_left' ⟨fun h i => h _ ⟨i,rfl⟩, by rintro h _ ⟨i,rfl⟩; exact h i⟩

theorem inputWidth_eq (raw us : List (Coeff n)) :
    CorrBatch.inputWidth raw us = max (rowWidth raw) (rowWidth us) := by
  apply le_antisymm
  · rw [CorrBatch.inputWidth_le, ← rowWidth_le, ← rowWidth_le]
    exact ⟨le_max_left .., le_max_right ..⟩
  · rw [max_le_iff, rowWidth_le, rowWidth_le, ← CorrBatch.inputWidth_le]

/-- Independent numerical inputs to the polynomial. The last thirteen
arguments are binary lengths, including both list counters. -/
def polynomial (m n wire rootWidth moveWidth r k matrix target roots moves free pc cap a d b q : ℕ) :=
  unit (m+n+wire+rootWidth+moveWidth+r+k+matrix+target+roots+moves+free+pc+cap+a+d+b+q)

/-- Substitute the actual counts, incoming addresses, cap and public scalar
fields. The shared list is charged only for the K rows transmitted. -/
def envelope (p : Plan) (m n wire rootWidth moveWidth R K a d : ℕ) (b q : ℤ) (pc : ℕ) :=
  count R K p.cap *
    polynomial m n wire rootWidth moveWidth (Moves.bits R) (Moves.bits K)
      (Moves.bits p.matrix) (Moves.bits p.target) (Moves.bits p.roots) (Moves.bits p.moves)
      (Moves.bits p.free) (Moves.bits pc) (Moves.bits p.cap) (Moves.bits a) (Moves.bits d)
      (Moves.bits b.natAbs) (Moves.bits q.natAbs)

theorem price_of_widths (p : Plan) (a d : ℕ) (b q : ℤ) (pc : ℕ)
    (hw : (cvpBits A t).length ≤ w)
    (hr : ∀ y ∈ raw, ∀ i, bits (y i) ≤ u) (hk : ∀ y ∈ us, ∀ i, bits (y i) ≤ v) :
    ListReturn.price p A t us raw a d b q pc ≤
      envelope p m n w u v raw.length us.length a d b q pc := by
  simp only [envelope, polynomial, Moves.bits_eq]
  apply Small.price
  have hi := (inputWidth_eq raw us).trans_le
    (max_le_max (rowWidth_le.mpr hr) (rowWidth_le.mpr hk))
  constructor <;> omega

/-- Measured specialization. No layout, support, positivity or nonempty
hypothesis is needed to bound the price expression. -/
def cost (p : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d : ℕ) (b q : ℤ) (pc : ℕ) : ℕ :=
  envelope p m n (InputBounds.publicLength A t) (rowWidth raw) (rowWidth us)
    raw.length us.length a d b q pc

theorem price_le (p : Plan) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d : ℕ) (b q : ℤ) (pc : ℕ) :
    ListReturn.price p A t us raw a d b q pc ≤ cost p A t us raw a d b q pc :=
  price_of_widths p a d b q pc (InputBounds.publicLength_eq A t).symm.le
    (rowWidth_le.mp le_rfl) (rowWidth_le.mp le_rfl)

/-- Package calls of different ranks, targets and layouts in a common
sequence. No restrictions are imposed on the choice of the next call. -/
structure Call where
  m : ℕ
  n : ℕ
  p : Plan
  A : Basis m n
  t : Fin m → ℚ
  us : List (Coeff n)
  raw : List (Coeff n)
  a : ℕ
  d : ℕ
  b : ℤ
  q : ℤ
  pc : ℕ

namespace Call

variable (c : Call)

abbrev R := c.raw.length
abbrev K := c.us.length
/-- Mathematical price of the imported implementation. Use cost for computation. -/
noncomputable abbrev price := ListReturn.price c.p c.A c.t c.us c.raw c.a c.d c.b c.q c.pc
noncomputable abbrev desc := ListReturn.layout c.p c.A c.t c.us c.raw c.a c.d c.b c.q
abbrev survivors := CleanList.survivors c.A c.t c.us c.raw c.p.cap
noncomputable abbrev endAt := CleanSetup.nextFree c.desc c.survivors.length c.n

theorem end_eq : c.endAt = c.p.free + cells c.m c.n c.R c.K c.survivors.length :=
  nextFree_eq ..

theorem end_le : c.endAt ≤ c.p.free + cells c.m c.n c.R c.K c.R :=
  (nextFree_bound c.p c.A c.t c.us c.raw c.a c.d c.b c.q).2.1

theorem end_size : c.endAt.size ≤ max c.p.free.size (cellBits c.m c.n c.R.size c.K.size) + 1 :=
  (nextFree_bound c.p c.A c.t c.us c.raw c.a c.d c.b c.q).2.2

end Call

#print axioms rowWidth
#print axioms inputWidth_eq
#print axioms polynomial
#print axioms envelope
#print axioms cost
#print axioms price_of_widths
#print axioms price_le
#print axioms Call.end_size

end CVPRelease.FinishRate
