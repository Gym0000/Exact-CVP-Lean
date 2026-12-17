import ExactCVP.ReleaseParityRowsPlaced

/-!
# Matrix-first draw storage and the pilot's data interface

The descriptor stores absolute addresses. No serialized quota, unary header
or relationship between the length of a quota encoding and an address is used.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open Spec (Coeff)
open CVP.Recombination (Draw)
open Pilot.Connecting (boolMatrix boolVec)
open BucketOrder (input)
open LabelMaterial (Returned)

variable {u n k b p Q ep ap xp l r h j out w H L : ℕ}
  {W : Window} {s z : Memory} {φ : Draw k n} {xs : List (Coeff n)} {q : List Bool}
  {P : Program} {t : State}

def offsetBase (p k n : ℕ) := p + k*n
def rowsBase (p k n : ℕ) := offsetBase p k n + k

/-- The four memory hypotheses of the descriptor hash call. These are
independent of the order of the two read-only draw fields. -/
structure HashInputs (ep ap xp l r h j out : ℕ) (I : R.Input u n k) (s : Memory) : Prop where
  desc : B.desc s u n k I.Q ep ap xp l r h j out
  offset : B.Tagged s ep (List.ofFn I.e)
  matrix : B.Tagged s ap (B.flat I.a)
  points : B.Tagged s xp (B.flat I.x)

/-- The semantic keys use the exact same pilot request, at caller addresses. -/
structure HasKeys (l r : ℕ) (I : R.Input u n k) (s : Memory) : Prop where
  left : B.KeysAt s l I.f
  right : B.KeysAt s r I.g

/-- Interface to the original offset-first theorem when the client already
uses that order. The matrix-first call is proved separately. -/
theorem HashInputs.pilot {I : R.Input u n k} (d : HashInputs ep ap xp l r h j out I s)
    (buckets : 2^k ≤ u) (lo : 257 < ep) (he : ep+k = ap) (ha : ap+k*n = xp)
    (hx : xp+u*n ≤ l) (hl : l+u = r) (hr : r+u ≤ W.hi) :
    Runs W B.hashCode s ((u+1)*(n+1)*(k+1)*22) (temps ∪ rg l u ∪ rg r u)
      (fun z => B.desc z u n k I.Q ep ap xp l r h j out ∧ HasKeys l r I z) := by
  apply (B.hash_run_desc buckets d.desc d.offset d.matrix d.points lo he ha hx hl hr).result
  exact fun _ _ key => ⟨key.1, key.2.1, key.2.2⟩

/-- A resident draw in the order matrix, offset, then space for parity rows.
There is no hypothesis about the destination, scratch, or either key buffer. -/
structure DrawEntry (b p Q l r h j out : ℕ) (φ : Draw k n) (xs : List (Coeff n))
    (s : Memory) : Prop where
  rows : s 100 = (xs.length : ℤ)
  columns : s 101 = (n : ℤ)
  source : s 103 = (b : ℤ)
  data : TableAt s b xs.get
  desc : B.desc s xs.length n k Q (offsetBase p k n) p (rowsBase p k n) l r h j out
  matrix : B.Tagged s p (B.flat (boolMatrix φ.1))
  offset : B.Tagged s (offsetBase p k n) (List.ofFn (boolVec φ.2))

theorem DrawEntry.entry (d : DrawEntry b p Q l r h j out φ xs s) :
    Entry b (rowsBase p k n) xs.get s :=
  ⟨d.rows, d.columns, d.source, d.desc.2.2.2.2.2.2.2.1, d.data⟩

theorem desc_keep (d : B.desc s u n k Q ep ap xp l r h j out)
    (keep : ∀ a, 201 ≤ a → a ≤ 213 → z a = s a) :
    B.desc z u n k Q ep ap xp l r h j out := by
  simp (disch := decide) only [B.desc, keep]
  exact d

theorem tagged_keep {ys : List Bool} (d : B.Tagged s p ys)
    (keep : ∀ a, p ≤ a → a < p+ys.length → z a = s a) :
    B.Tagged z p ys := fun i => (keep _ (by omega) (by omega)).trans (d i)

/-- The source may end at the very first matrix word. The destination
may likewise end exactly at the exclusive address limit. -/
theorem draw_layout (lo : 258 ≤ b) (sep : b+u*n ≤ p)
    (hi : rowsBase p k n + u*n ≤ W.hi) :
    Layout W b (rowsBase p k n) u n := by
  have order : p ≤ rowsBase p k n := by unfold rowsBase offsetBase; omega
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, hi⟩, apart_disjoint (.inl (sep.trans order))⟩

theorem DrawEntry.keep (d : DrawEntry b p Q l r h j out φ xs s)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p)
    (f : Frame (rowsBase p k n) xs.length n s z) :
    DrawEntry b p Q l r h j out φ xs z := by
  have hp : 256 < p := by omega
  have order : p ≤ rowsBase p k n := by unfold rowsBase offsetBase; omega
  refine ⟨(f.args 100 (by decide) (by decide)).trans d.rows,
    (f.args 101 (by decide) (by decide)).trans d.columns,
    (f.args 103 (by decide) (by decide)).trans d.source, ?_, desc_keep d.desc f.desc,
    tagged_keep d.matrix ?_, tagged_keep d.offset ?_⟩
  · intro a c
    have := Edge.flat_bound a c
    exact (f.high _ (by omega) (.inl (by omega))).trans (d.data a c)
  · intro a low high
    rw [R.Input.flat_length] at high
    exact f.high _ (by omega) (.inl (by unfold rowsBase offsetBase; omega))
  · intro a low high
    rw [List.length_ofFn] at high
    exact f.high _ (by unfold offsetBase at low; omega) (.inl high)

theorem DrawEntry.hashInputs (d : DrawEntry b p Q l r h j out φ xs s)
    (tags : B.Tagged s (rowsBase p k n) (B.flat (parities xs.get)))
    (eq : B.pack q = Q) :
    HashInputs (offsetBase p k n) p (rowsBase p k n) l r h j out (input φ xs q) s := by
  refine ⟨?_, d.offset, d.matrix, tags⟩
  rw [BucketOrder.Q_eq_pack, eq]
  exact d.desc

/-- All quota representations of the same number work in this one memory. -/
structure Prepared (b p Q l r h j out : ℕ) (φ : Draw k n) (xs : List (Coeff n))
    (s z : Memory) : Prop where
  result : Result b (rowsBase p k n) xs.get s z
  resident : DrawEntry b p Q l r h j out φ xs z
  ready : ∀ q, B.pack q = Q →
    HashInputs (offsetBase p k n) p (rowsBase p k n) l r h j out (input φ xs q) z

theorem prepare_exact (d : DrawEntry b p Q l r h j out φ xs s)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hi : rowsBase p k n + xs.length*n ≤ W.hi)
    (fit : FitsTable w xs.get) (wide : width xs.length n w ≤ (W.env 0).width) :
    ∃ z, ExactRun W parityText s z (ticks xs.length n) (writes (rowsBase p k n) xs.length n) ∧
      Prepared b p Q l r h j out φ xs s z := by
  obtain ⟨z, path, res⟩ := parity_exact (draw_layout lo sep hi) d.entry fit wide
  have resident := d.keep lo sep res.frame
  exact ⟨z, path, res, resident, fun _ eq => resident.hashInputs res.tagged eq⟩

theorem prepare_run (d : DrawEntry b p Q l r h j out φ xs s)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hi : rowsBase p k n + xs.length*n ≤ W.hi)
    (fit : FitsTable w xs.get) (wide : width xs.length n w ≤ (W.env 0).width) :
    Runs W parityText s (ticks xs.length n) (writes (rowsBase p k n) xs.length n)
      (Prepared b p Q l r h j out φ xs s) ∧
    PrefixIn parityText s (ticks xs.length n) (writes (rowsBase p k n) xs.length n) := by
  obtain ⟨_, path, res⟩ := prepare_exact d lo sep hi fit wide
  exact ⟨path.runs res, path.writes⟩

theorem prepare_placed (d : DrawEntry b p Q l r h j out φ xs t.mem)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hi : rowsBase p k n + xs.length*n ≤ H)
    (fit : FitsTable w xs.get) (live : t.halted = false)
    (code : At P t.pc (parityProgram t.pc)) (limit : t.pc+15 ≤ L) :
    ∃ v, Returned (window H xs.length n w) L P t v 15 (ticks xs.length n)
        (writes (rowsBase p k n) xs.length n) ∧
      Prepared b p Q l r h j out φ xs t.mem v.mem ∧
      v.time ≤ t.time + bitCost H L xs.length n w ∧
      ∀ a ≤ ticks xs.length n, ∀ y ∈ (run P a t).support,
        Frame (rowsBase p k n) xs.length n t.mem y.mem ∧
        DrawEntry b p Q l r h j out φ xs y.mem := by
  obtain ⟨_, path, res⟩ := prepare_exact (W := window H xs.length n w)
    d lo sep hi fit (window_wide ..)
  obtain ⟨v, ret, done⟩ := LabelMaterial.placed (post := Prepared b p Q l r h j out φ xs t.mem)
    path res live code limit
  refine ⟨v, ret, done, by rw [← cost_eq]; exact ret.time, ?_⟩
  intro a ha y hy
  have f := frame_of (by unfold rowsBase offsetBase; omega) (ret.frame a ha y hy)
  exact ⟨f, d.keep lo sep f⟩

#print axioms HashInputs.pilot
#print axioms DrawEntry.hashInputs
#print axioms prepare_exact
#print axioms prepare_run
#print axioms prepare_placed

end CVPRelease.ParityRows
