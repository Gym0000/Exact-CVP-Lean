import ExactCVP.ReleaseListHeadersRead

/-!
# Recovery across intervening allocations

Here f is the frontier on entry to hot setup, and F is the (possibly
larger) frontier on entry to this adapter. Only the selected descriptors
are needed. No register holding an old scale or the other cache is used.
-/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State bits)
open Spec (Basis Coeff)
open RSA.RAM.Lib (WordsAt)
open TapeRAM (Tape)
open ActualTags (queries)
open WarmClear (leftBase rightBase scoreBase gramBase scaleAt afterSide Cleared)
open WarmClear.Caches (leftCache rightCache mag)
open HotSetup (shift finish Ready)
open CVPBase.Distance (denominator)

inductive Side where
  | left
  | right

namespace Side
def variant : Side → Variant
  | .left => .left
  | .right => .right

def base (side : Side) (f m n : ℕ) :=
  match side with
  | .left => leftBase (shift f m n) n
  | .right => rightBase (shift f m n) m n

def cache (side : Side) (f m n : ℕ) :=
  match side with
  | .left => leftCache (shift f m n) m n
  | .right => rightCache (shift f m n) m n

def query {m n : ℕ} (side : Side) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) :=
  match side with
  | .left => (queries B t w).1
  | .right => (queries B t w).2

def view {m n : ℕ} (side : Side) (f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) :=
  shifted (side.base f m n) m n (denominator B (side.query B t w))

theorem bounds (side : Side) (f m n : ℕ) :
    f ≤ side.base f m n ∧ afterSide (side.base f m n) m n ≤ side.cache f m n ∧
    side.cache f m n + CacheRAM.cells n ≤ finish f m n := by
  cases side <;> simp only [base, cache, finish, WarmClear.Caches.finish, rightCache, leftCache,
    WarmClear.limit, rightBase, leftBase, WarmClear.after_eq, shift] <;> omega

theorem duration (side : Side) : ticks side.variant = 24 := by cases side <;> rfl

end Side

variable {m n p f b F : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
  {x z : State} {s u : Memory} {side : Side}

/-- No preservation at the old cursor, and none below 265. -/
def Retained (cursor : ℕ) (s u : Memory) : Prop :=
  ∀ i, 265 ≤ i → i < cursor → u i = s i

/-- The original two headers are included even when both dimensions vanish. -/
theorem wire_end (r : Ready true x p f b B t w z) (hp : p ≤ f) :
    p + (CVPRelease.Input.fields B t).length ≤ finish f m n := by
  rw [CVPRelease.Input.fields_length, CVPRelease.Input.fieldCount]
  rcases r.again.end_wire with room | ⟨rfl, rfl, _⟩
  · change p+2+2*(m*n)+2*m ≤ finish f m n at room
    omega
  · rw [HotSetup.finish_eq]; omega

theorem Retained.wire (old : Retained (finish f m n) z.mem s)
    (r : Ready true x p f b B t w z) (hp : p ≤ f) :
    WordsAt s p (CVPRelease.Input.fields B t) := by
  have := wire_end r hp
  have := r.again.high
  exact fun i => (old _ (by omega) (by omega)).trans (r.again.wire i)

/-- The last cache word is positive. Cleanliness alone forces the new
frontier past the entire saved allocation. -/
theorem Retained.frontier (old : Retained (finish f m n) z.mem s)
    (r : Ready true x p f b B t w z) (hp : p ≤ f) (clean : Guest.Clean F s) :
    finish f m n ≤ F := by
  obtain ⟨i, eq, pos⟩ := r.result.last
  change finish f m n = i+1 at eq
  have lt : f < finish f m n := by rw [HotSetup.finish_eq]; omega
  have := r.again.high
  by_contra! bad
  exact pos.ne' ((old i (by omega) (by omega)).symm.trans (clean i (by omega)))

/-- Only the original dimensions, wire and moves, and the selected two
pointers are inherited here. The dynamic scalar inputs may be reinstalled. -/
structure Descriptors (side : Side) (s u : Memory) : Prop where
  wire : u 239 = s 239
  cols : u 240 = s 240
  rows : u 241 = s 241
  moves : u 224 = s 224
  base : u (slots side.variant).base.val = s (slots side.variant).base.val
  cache : u (slots side.variant).cache.val = s (slots side.variant).cache.val

theorem Descriptors.refl (side : Side) (s : Memory) : Descriptors side s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem selected_ptr (side : Side) (r : Ready true x p f b B t w z) :
    z.mem (slots side.variant).base.val = (side.base f m n : ℤ) ∧
    z.mem (slots side.variant).cache.val = (side.cache f m n : ℤ) := by
  cases side
  · exact ⟨r.result.ptr.left, r.result.ptr.first⟩
  · exact ⟨r.result.ptr.right, r.result.ptr.second⟩

structure Bank (side : Side) (f b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (s : Memory) : Prop where
  cleared : Cleared (side.base f m n) B (side.query B t w) s
  gram : HotSetup.Gram (side.base f m n) (side.cache f m n) B (side.query B t w) s
  small : (denominator B (side.query B t w)).size ≤ mag m n b

theorem selected_bank (side : Side) (r : Ready true x p f b B t w z) :
    Bank side f b B t w z.mem := by
  obtain ⟨l, k⟩ := r.gram rfl
  have wl := r.leftBits
  have wr := r.rightBits
  simp only [r.result.ptr.left, r.result.ptr.first, r.result.ptr.right, r.result.ptr.second,
    Int.toNat_natCast] at l k wl wr
  cases side
  · refine ⟨r.result.left, l, ?_⟩
    have bound := wl.1
    rw [r.result.left.product.2.1] at bound
    exact bound
  · refine ⟨r.result.right, k, ?_⟩
    have bound := wr.1
    rw [r.result.right.product.2.1] at bound
    exact bound

/-- Rational cache facts transfer by equality of the five kinds of
physical cells. Independence is already accounted for by Ready. -/
theorem transport_gram {q c : ℕ} (g : HotSetup.Gram q c B t s) (data : Cleared q B t u)
    (eq : ∀ i, c ≤ i → i < c+CacheRAM.cells n → u i = s i) :
    HotSetup.Gram q c B t u := by
  have a := WarmClear.Caches.keep_cache g.materialized eq
  refine ⟨a, a.flat, HotSetup.read_cache a, a.den.trans data.scale.symm, ?_⟩
  intro i
  have old := g.rational i
  simp only [a.prev, a.diag, a.den, a.target, a.entries, g.materialized.prev,
    g.materialized.diag, g.materialized.den, g.materialized.target, g.materialized.entries] at old ⊢
  exact old

theorem Bank.keep (bank : Bank side f b B t w s) (low : 265 ≤ f)
    (old : Retained (finish f m n) s u) : Bank side f b B t w u := by
  obtain ⟨start, sep, stop⟩ := side.bounds f m n
  have data := HotSetup.retain_instance (v := u) bank.cleared
    (fun i l h => old i (by omega) (by omega))
  have le : side.base f m n ≤ afterSide (side.base f m n) m n := by
    rw [WarmClear.after_eq]; omega
  exact ⟨data, transport_gram bank.gram data (fun i l h => old i (by omega) (by omega)),
    bank.small⟩

theorem retained_bank (side : Side) (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem s) : Bank side f b B t w s :=
  (selected_bank side r).keep (r.again.high.trans hp) old

#print axioms Side.variant
#print axioms Side.bounds
#print axioms Retained.wire
#print axioms Retained.frontier
#print axioms selected_bank
#print axioms transport_gram
#print axioms retained_bank
end CVPRelease.ListHeaders
