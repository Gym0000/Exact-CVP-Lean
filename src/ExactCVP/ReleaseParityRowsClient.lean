import ExactCVP.ReleaseParityRowsHash

/-!
# A client that immediately invokes the hash prefix of the resident program

The converter has no key capacity requirement. This client additionally
reserves the two key ranges and uses a window that can price a k-bit key.
The remainder of the resident text can follow at the very next instruction.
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
open BucketOrder (input)
open B.HashRAM (hashTicks rowTicks)

variable {W : Window} {s y z : Memory} {b p Q l r h j out u n k w : ℕ}
  {φ : Draw k n} {xs : List (Coeff n)}

/-- The client is just the two existing fragments in sequence. -/
def clientText : Text := .seq parityText B.hashCode
def clientProgram (pc : ℕ) : Program := fragment ctl (lowered clientText) pc
def hashProgram (pc : ℕ) : Program := fragment ctl (lowered B.hashCode) pc
def clientTicks (u n k : ℕ) := ticks u n + hashTicks u n k
def clientWrites (xp l r u n : ℕ) := writes xp u n ∪ hashWrites l r u

theorem client_clean : coinFree (lowered clientText) = true :=
  coinFree_seq parity_clean B.hashCode_clean

theorem hash_size : (lowered B.hashCode).size = 58 := rfl
theorem client_size : (lowered clientText).size = 73 := rfl

theorem client_split (pc : ℕ) :
    clientProgram pc = parityProgram pc ++ hashProgram (pc+15) := by
  change fragment ctl (.seq (lowered parityText) (lowered B.hashCode)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, parity_size]
  rfl

theorem client_rate (u n k : ℕ) :
    clientTicks u n k = 13 + u*(10*n + k*(14*n+22) + 18) := by
  unfold clientTicks ticks hashTicks rowTicks
  ring

theorem mem_clientWrites {a xp : ℕ} : a ∈ clientWrites xp l r u n ↔
    ((20 ≤ a ∧ a < 46) ∨ a = 256) ∨ (xp ≤ a ∧ a < xp+u*n) ∨
      (l ≤ a ∧ a < l+u) ∨ (r ≤ a ∧ a < r+u) := by
  rw [clientWrites, Finset.mem_union, mem_writes, mem_hashWrites]
  omega

/-- Quota representations are logical witnesses. No encoded header is
built, read or written by this client. -/
theorem quota_exists (Q : ℕ) : ∃ q, B.pack q = Q := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases zero : Q = 0
    · exact ⟨[], zero.symm⟩
    obtain ⟨q, hq⟩ := ih (Q/2) (by omega)
    let bit := decide (Q%2 = 1)
    refine ⟨q ++ [bit], ?_⟩
    have snoc : B.pack (q ++ [bit]) = 2*B.pack q + bit.toNat := by
      rw [B.pack, List.foldl_append]
      rfl
    rw [snoc, hq]
    by_cases odd : Q%2 = 1
    · simp only [bit, odd, decide_true, Bool.toNat_true]
      omega
    · simp only [bit, odd, decide_false, Bool.toNat_false]
      omega

theorem hash_layout (lo : 258 ≤ p) (hx : rowsBase p k n + u*n ≤ l)
    (hl : l+u ≤ r) (hr : r+u ≤ W.hi) (keys : 2^k ≤ W.hi) :
    HashLayout W (offsetBase p k n) p (rowsBase p k n) l r u n k := by
  unfold rowsBase offsetBase at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, hx, hl, hr, keys⟩

/-- The same descriptor and tags serve all encodings of Q. The keys are
even independent of the value of Q, since the hash never reads register 205. -/
structure Keyed (b p Q l r h j out : ℕ) (φ : Draw k n) (xs : List (Coeff n))
    (s : Memory) : Prop where
  resident : DrawEntry b p Q l r h j out φ xs s
  tagged : B.Tagged s (rowsBase p k n) (B.flat (parities xs.get))
  keys : ∀ q, HasKeys l r (input φ xs q) s

theorem Keyed.pilot (d : Keyed b p Q l r h j out φ xs z) {q : List Bool}
    (eq : B.pack q = Q) :
    HashInputs (offsetBase p k n) p (rowsBase p k n) l r h j out (input φ xs q) z ∧
      B.KeysAt z l (input φ xs q).f ∧ B.KeysAt z r (input φ xs q).g :=
  ⟨d.resident.hashInputs d.tagged eq, (d.keys q).left, (d.keys q).right⟩

/-- Physical keys are the split-path identifiers in original occurrence order. -/
theorem Keyed.at_index (d : Keyed b p Q l r h j out φ xs z) (i : Fin xs.length) :
    z (l+i.val) = (BucketOrder.key (TileRows.leftBit φ) (List.finRange k) (xs.get i) : ℤ) ∧
    z (r+i.val) = (BucketOrder.key (TileRows.rightBit φ) (List.finRange k) (xs.get i) : ℤ) := by
  rw [(d.keys []).left i, (d.keys []).right i, BucketOrder.f_eq_key, BucketOrder.g_eq_key]
  exact ⟨rfl, rfl⟩

theorem DrawEntry.keep_hash (d : DrawEntry b p Q l r h j out φ xs y)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p)
    (g : HashLayout W (offsetBase p k n) p (rowsBase p k n) l r xs.length n k)
    (f : SameOutside (hashWrites l r xs.length) y z) :
    DrawEntry b p Q l r h j out φ xs z := by
  have hl := g.left
  have hx := g.xEnd
  have hp : p ≤ rowsBase p k n := by unfold rowsBase offsetBase; omega
  have reg (a : ℕ) (ha : 100 ≤ a) (hb : a ≤ 213) : z a = y a :=
    f a (by rw [mem_hashWrites]; omega)
  have high (a : ℕ) (ha : 256 < a) (hb : a < l) : z a = y a :=
    f a (by rw [mem_hashWrites]; omega)
  refine ⟨(reg _ (by decide) (by decide)).trans d.rows,
    (reg _ (by decide) (by decide)).trans d.columns,
    (reg _ (by decide) (by decide)).trans d.source, ?_,
    desc_keep d.desc (fun a ha hb => reg a (by omega) hb),
    tagged_keep d.matrix ?_, tagged_keep d.offset ?_⟩
  · intro i t
    have := Edge.flat_bound i t
    exact (high _ (by omega) (by omega)).trans (d.data i t)
  · intro a ha hb
    rw [R.Input.flat_length] at hb
    exact high a (by omega) (hb.trans_le g.aEnd)
  · intro a ha hb
    rw [List.length_ofFn] at hb
    exact high a (g.eHigh.trans_le ha) (hb.trans_le g.eEnd)

theorem Prepared.hash (d : Prepared b p Q l r h j out φ xs s y)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p)
    (g : HashLayout W (offsetBase p k n) p (rowsBase p k n) l r xs.length n k) :
    ∃ z, ExactRun W B.hashCode y z (hashTicks xs.length n k) (hashWrites l r xs.length) ∧
      Keyed b p Q l r h j out φ xs z := by
  obtain ⟨q, eq⟩ := quota_exists Q
  obtain ⟨v, path, kept, keys⟩ := hash_exact g (d.ready q eq)
  exact ⟨v, path, d.resident.keep_hash lo sep g path.frame, kept.points,
    fun _ => ⟨keys.left, keys.right⟩⟩

/-- No positivity assumption on the row count, dimension or hash width.
There is no assumption that the number of buckets fits the row count. -/
theorem client_exact (d : DrawEntry b p Q l r h j out φ xs s)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : rowsBase p k n + xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (hr : r+xs.length ≤ W.hi) (keys : 2^k ≤ W.hi)
    (fit : FitsTable w xs.get) (wide : width xs.length n w ≤ (W.env 0).width) :
    ∃ z, ExactRun W clientText s z (clientTicks xs.length n k)
        (clientWrites (rowsBase p k n) l r xs.length n) ∧
      Keyed b p Q l r h j out φ xs z := by
  obtain ⟨_, first, prepared⟩ := prepare_exact (W := W) d lo sep (by omega) fit wide
  obtain ⟨v, second, done⟩ := prepared.hash lo sep (hash_layout (by omega) hx hl hr keys)
  exact ⟨v, (first.enlarge Finset.subset_union_left).seq (second.enlarge Finset.subset_union_right),
    done⟩

theorem client_run (d : DrawEntry b p Q l r h j out φ xs s)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : rowsBase p k n + xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (hr : r+xs.length ≤ W.hi) (keys : 2^k ≤ W.hi)
    (fit : FitsTable w xs.get) (wide : width xs.length n w ≤ (W.env 0).width) :
    Runs W clientText s (clientTicks xs.length n k) (clientWrites (rowsBase p k n) l r xs.length n)
      (fun z => Keyed b p Q l r h j out φ xs z ∧
        SameOutside (clientWrites (rowsBase p k n) l r xs.length n) s z) ∧
    PrefixIn clientText s (clientTicks xs.length n k) (clientWrites (rowsBase p k n) l r xs.length n) := by
  obtain ⟨_, path, done⟩ := client_exact d lo sep hx hl hr keys fit wide
  exact ⟨path.runs ⟨done, path.frame⟩, path.writes⟩

#print axioms clientText
#print axioms clientProgram
#print axioms hashProgram
#print axioms clientTicks
#print axioms client_split
#print axioms client_rate
#print axioms quota_exists
#print axioms Keyed.pilot
#print axioms Keyed.at_index
#print axioms Prepared.hash
#print axioms client_exact
#print axioms client_run

end CVPRelease.ParityRows
