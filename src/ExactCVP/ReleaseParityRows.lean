import ExactCVP.ReleaseBucketOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseParityRowsTest

/-!
# Paid parity rows for the resident pilot

`parityText` is a fixed 15-instruction returning fragment. It takes the
row count, dimension, signed source base and destination base in registers
100, 101, 103 and 208. It writes only registers 20 through 24, control
256 and the destination interval. The high arrays have exclusive ends.
The loop visits flat positions in descending order and stores the pilot
tag 1 for even coefficients and 2 for odd coefficients.

* `parity_exact`, `parity_run`, `paid` and `from_memory` are the generic
  interfaces. `Result.words` and `Result.tagged` express the same memory
  as signed residue equations and as a flattened pilot list.
* `time_eq` computes the actual change of the machine's clock. `cost_bound`
  bounds the charge by the number of cells plus one times a polynomial in
  the address, dimension and input bit lengths. `accesses` specifies the
  ordered loads and stores at every tick.
* `prepare_run` and `prepare_placed` take caller-supplied bounds. `contract`
  and `relocated` below derive sufficient bounds from the inputs alone.
  The draw occupies matrix, offset, then parity rows, starting at p.
  No wire header or padding is required.
* `hash_run_desc` permits both orders of the draw fields and uses the
  original pilot code. `client_run`, `next_pc` and `work_prefix` check the
  actual calls, including the handoff to the resident sorting suffix.
  Only this client writes the additional hash scratch and key arrays.
* `empty`, `no_rows`, `no_columns`, `zero_width` and `Test.signed` check
  the degenerate and signed cases.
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
open LabelMaterial (Returned)
open BucketOrder (input)

variable {W : Window} {s z : Memory} {P : Program} {t : State}
  {u n k b p Q ep ap xp l r h j out w : ℕ} {φ : Draw k n} {xs : List (Coeff n)}

/-- The magnitude width used for pricing is a property of the input.
The RAM code has no width register and performs no preliminary scan. -/
def magnitudeWidth (X : IntTable u n) : ℕ :=
  (List.ofFn fun i => (List.ofFn fun j => (X i j).natAbs.size).foldr max 0).foldr max 0

private theorem fold_max_le (ys : List ℕ) : ys.foldr max 0 ≤ w ↔ ∀ a ∈ ys, a ≤ w := by
  induction ys with
  | nil => simp
  | cons a ys ih => simp [ih]

theorem magnitudeWidth_le {X : IntTable u n} : magnitudeWidth X ≤ w ↔ FitsTable w X := by
  simp [magnitudeWidth, fold_max_le, List.mem_ofFn, FitsTable, Edge.Fits, bits, FasterSVP.RAM.bits]

theorem fits (X : IntTable u n) : FitsTable (magnitudeWidth X) X :=
  magnitudeWidth_le.mp le_rfl

/-- The source is precisely the concatenation of the original signed rows,
including repetitions. No parity or tagging is assumed in the source. -/
theorem raw_iff : TableAt s b xs.get ↔ WordsAt s b (xs.flatMap List.ofFn) := by
  rw [Edge.tableAt_iff_words, List.flatMap_def]
  change WordsAt s b (List.ofFn (fun i => List.ofFn (xs.get i))).flatten ↔ _
  rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem DrawEntry.of_words (ru : s 100 = (xs.length : ℤ)) (rn : s 101 = (n : ℤ))
    (rb : s 103 = (b : ℤ)) (raw : WordsAt s b (xs.flatMap List.ofFn))
    (desc : B.desc s xs.length n k Q (p+k*n) p (p+k*n+k) l r h j out)
    (matrix : B.Tagged s p (B.flat (boolMatrix φ.1)))
    (offset : B.Tagged s (p+k*n) (List.ofFn (boolVec φ.2))) :
    DrawEntry b p Q l r h j out φ xs s :=
  ⟨ru, rn, rb, raw_iff.mpr raw, desc, matrix, offset⟩

theorem Frame.descriptor (f : Frame xp u n s z)
    (d : B.desc s u n k Q ep ap xp l r h j out) :
    B.desc z u n k Q ep ap xp l r h j out := desc_keep d f.desc

/-- Preservation also applies to a read-only array above the output. -/
theorem Frame.tagged {ys : List Bool} (f : Frame xp u n s z) (lo : 256 < p)
    (free : Disjoint (rg p ys.length) (rg xp (u*n))) (d : B.Tagged s p ys) :
    B.Tagged z p ys := by
  apply tagged_keep d
  intro a ha hb
  have away := Finset.disjoint_left.mp free (mem_rg.mpr ⟨ha,hb⟩)
  rw [mem_rg] at away
  exact f.high a (by omega) (by omega)

/-- The original hash theorem requires an offset-first layout. At the
matrix-first addresses its two equalities hold precisely for k = 0. -/
theorem original_order_iff (p k n : ℕ) :
    (offsetBase p k n + k = p ∧ p+k*n = rowsBase p k n) ↔ k = 0 := by
  unfold rowsBase offsetBase
  constructor
  · omega
  · rintro rfl
    simp

/-- At width zero the two layout conventions agree. The very same loaded
memory can be passed directly to the original descriptor theorem when its
capacity and key-buffer hypotheses hold. -/
theorem Prepared.pilot_zero {ψ : Draw 0 n} {q : List Bool}
    (d : Prepared b p Q l r h j out ψ xs s z) (eq : B.pack q = Q)
    (pos : 0 < xs.length) (lo : 258 ≤ p) (hx : p+xs.length*n ≤ l)
    (hl : l+xs.length = r) (hr : r+xs.length ≤ W.hi) :
    Runs W B.hashCode z ((xs.length+1)*(n+1)*(0+1)*22)
      (temps ∪ rg l xs.length ∪ rg r xs.length)
      (fun v => B.desc v xs.length n 0 Q p p p l r h j out ∧
        HasKeys l r (input ψ xs q) v) := by
  have ready := d.ready q eq
  simp only [rowsBase, offsetBase, Nat.zero_mul, Nat.add_zero] at ready
  have path := ready.pilot (by omega) lo (by omega) (by simp) hx hl hr
  rw [BucketOrder.Q_eq_pack, eq] at path
  exact path

/-- Tight conversion window. Neither the quota nor the key capacity
contributes to the cost of building the parity rows. -/
def drawWindow (p k : ℕ) (xs : List (Coeff n)) : Window :=
  window (rowsBase p k n + xs.length*n) xs.length n (magnitudeWidth xs.get)

/-- No address limit, width or bucket-count hypothesis is needed by this
interface. All thirteen descriptor words, including unused pointers, persist. -/
theorem contract (d : DrawEntry b p Q l r h j out φ xs s) (lo : 258 ≤ b)
    (sep : b+xs.length*n ≤ p) :
    Runs (drawWindow p k xs) parityText s (6+10*(xs.length*n))
        (writes (p+k*n+k) xs.length n) (Prepared b p Q l r h j out φ xs s) ∧
      PrefixIn parityText s (6+10*(xs.length*n)) (writes (p+k*n+k) xs.length n) ∧
      (writes (p+k*n+k) xs.length n).card = 6 + xs.length*n := by
  obtain ⟨path, pre⟩ := prepare_run (W := drawWindow p k xs) d lo sep le_rfl
    (fits xs.get) (window_wide ..)
  rw [rate] at path pre
  exact ⟨path, pre, writes_card (by omega) _ _⟩

/-- Deterministic return at any PC. One final memory works for every
encoding of the descriptor's quota, including any number of leading zeros. -/
theorem relocated (d : DrawEntry b p Q l r h j out φ xs t.mem) (lo : 258 ≤ b)
    (sep : b+xs.length*n ≤ p) (live : t.halted = false)
    (code : At P t.pc (parityProgram t.pc)) :
    ∃ v, Returned (drawWindow p k xs) (t.pc+15) P t v 15 (ticks xs.length n)
        (writes (p+k*n+k) xs.length n) ∧
      Prepared b p Q l r h j out φ xs t.mem v.mem ∧
      v.time = t.time + charge t.pc b (p+k*n+k) xs.length n t.mem ∧
      charge t.pc b (p+k*n+k) xs.length n t.mem ≤
        bitCost (p+k*n+k+xs.length*n) (t.pc+15) xs.length n (magnitudeWidth xs.get) ∧
      (∀ q, B.pack q = Q →
        B.desc v.mem xs.length n k (input φ xs q).Q (p+k*n) p (p+k*n+k) l r h j out ∧
        B.Tagged v.mem (p+k*n) (List.ofFn (input φ xs q).e) ∧
        B.Tagged v.mem p (B.flat (input φ xs q).a) ∧
        B.Tagged v.mem (p+k*n+k) (B.flat (input φ xs q).x)) ∧
      ∀ i ≤ ticks xs.length n, ∀ y ∈ (run P i t).support,
        Frame (p+k*n+k) xs.length n t.mem y.mem ∧ DrawEntry b p Q l r h j out φ xs y.mem := by
  obtain ⟨v, ret, post, bound, pre⟩ :=
    prepare_placed d lo sep le_rfl (fits xs.get) live code le_rfl
  have eq := time_eq (W := drawWindow p k xs) (draw_layout lo sep le_rfl) d.entry
    (fits xs.get) (window_wide ..) live code ret.result
  rw [eq] at bound
  refine ⟨v, ret, post, eq, Nat.le_of_add_le_add_left bound, ?_, pre⟩
  intro q hq
  have ready := post.ready q hq
  exact ⟨ready.desc, ready.offset, ready.matrix, ready.points⟩

/-- End-to-end client with the smallest common limit for the two key
buffers and the pilot's capacity bound. No allocation or clearing up to
that limit is performed. The only high writes are the three output ranges. -/
theorem interoperable (d : DrawEntry b p Q l r h j out φ xs t.mem)
    (lo : 258 ≤ b) (sep : b+xs.length*n ≤ p) (hx : p+k*n+k+xs.length*n ≤ l)
    (hl : l+xs.length ≤ r) (live : t.halted = false)
    (code : At P t.pc (clientProgram t.pc)) :
    ∃ v z, Handoff (max (r+xs.length) (2^k)) (t.pc+73) (magnitudeWidth xs.get)
        b p Q l r h j out φ xs P t v z ∧
      v.time = t.time + charge t.pc b (p+k*n+k) xs.length n t.mem ∧
      ∀ q, B.pack q = Q →
        HashInputs (p+k*n) p (p+k*n+k) l r h j out (input φ xs q) z.mem ∧
        B.KeysAt z.mem l (input φ xs q).f ∧ B.KeysAt z.mem r (input φ xs q).g := by
  obtain ⟨v, z, hand⟩ := client_placed d lo sep hx hl (le_max_left _ (2^k)) (le_max_right ..)
    (fits xs.get) live code le_rfl
  rw [client_split] at code
  have eq := time_eq (W := drawWindow p k xs) (draw_layout lo sep le_rfl) d.entry
    (fits xs.get) (window_wide ..) live code.left hand.convert.result
  exact ⟨v, z, hand, eq, fun _ hq => hand.keyed.pilot hq⟩

#print axioms parityText
#print axioms parityProgram
#print axioms B.hashCode
#print axioms R.workText
#print axioms clientText
#print axioms clientProgram
#print axioms client_clean
#print axioms hash_size
#print axioms client_size
#print axioms work_split
#print axioms program_length
#print axioms writes_card
#print axioms cost_bound
#print axioms parity_exact
#print axioms parity_run
#print axioms paid
#print axioms from_memory
#print axioms raw_iff
#print axioms DrawEntry.of_words
#print axioms Frame.descriptor
#print axioms Frame.tagged
#print axioms original_order_iff
#print axioms Prepared.pilot_zero
#print axioms magnitudeWidth_le
#print axioms contract
#print axioms relocated
#print axioms hash_run_desc
#print axioms client_run
#print axioms work_prefix
#print axioms interoperable
#print axioms Test.signed

end CVPRelease.ParityRows
