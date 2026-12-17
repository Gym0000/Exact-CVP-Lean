import ExactCVP.ReleasePrefixSum
import ExactCVP.ReleasePrefixMin

/-!
Two-pass preprocessing for signed costs. Register 26 holds the actual minimum.
The second pass writes one exact integer difference per input, in input order.
These differences also have a natural-number array representation.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Prefix

/-- Gap words as naturals. The conversion is exact on every cost in the list. -/
def gaps (xs : List ℤ) (ne : xs ≠ []) : List ℕ :=
  xs.map fun x => (x - xs.min ne).toNat

@[simp] theorem length_gaps (xs : List ℤ) (ne : xs ≠ []) : (gaps xs ne).length = xs.length :=
  List.length_map _

variable {xs : List ℤ} {i j : ℕ}

theorem gap_exact (ne : xs ≠ []) {x : ℤ} (hx : x ∈ xs) :
    ((x - xs.min ne).toNat : ℤ) = x - xs.min ne :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (List.min_le_of_mem hx))

theorem encode_gaps (ne : xs ≠ []) :
    encode (gaps xs ne) = xs.map (fun x => x - xs.min ne) := by
  unfold encode gaps
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact gap_exact ne hx

theorem gap_bits (ne : xs ≠ []) {x : ℤ} (hx : x ∈ xs) :
    bits (x - xs.min ne) ≤ costBits xs + 1 :=
  bits_sub_bound _ _ (le_costBits hx) (le_costBits (List.min_mem ne))

theorem gaps_bounded (ne : xs ≠ []) : ∀ a ∈ gaps xs ne, a < 2^(costBits xs + 1) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  apply Nat.size_le.mp
  change bits (((x - xs.min ne).toNat : ℕ) : ℤ) ≤ _
  rw [gap_exact ne hx]
  exact gap_bits ne hx

/-- Subtract the signed minimum and write the difference via the current index. -/
def gapStep : Text := .seq (.atom (.sub r[25] r[24] r[26])) publish

/-- The second pass is also usable when a caller has retained the minimum in 26. -/
def subtractText : Text := scan gapStep

/-- Standalone two-pass preprocessing. Both passes read the same unmodified input. -/
def gapText : Text := .seq minimumText subtractText

theorem subtract_clean : coinFree (lowered subtractText) = true := rfl
theorem gap_clean : coinFree (lowered gapText) = true := rfl

def subtractCost (n : ℕ) := 10*n + 6
def gapCost (n : ℕ) := 21*n + 13

theorem gapCost_eq (n : ℕ) : gapCost n = minimumCost n + subtractCost n := by
  unfold gapCost minimumCost subtractCost
  omega

/-- No conversion to unsigned data occurs in the physical loop. -/
def GapInv (xs : List ℤ) (q : ℕ) (μ : ℤ) (i : ℕ) (m : Memory) : Prop :=
  m 26 = μ ∧ Table m q i (fun a => word xs a - μ)

variable {w : Window} {p q : ℕ} {m u : Memory}

theorem gap_stable (xs : List ℤ) (hq : 257 < q) (μ : ℤ) : Stable (GapInv xs q μ) := by
  rintro i a v f ⟨acc, tab⟩
  exact ⟨(f 26 (by simp)).trans acc, tab.cursor hq f⟩

theorem gap_round (ne : xs ≠ []) (h : Layout w p q xs.length) (width : costBits xs ≤ w.width)
    (hi : i < xs.length) (dst : m 201 = (q : ℤ)) (idx : m 21 = (i : ℤ))
    (val : m 24 = word xs i) (inv : GapInv xs q (xs.min ne) i m) :
    Runs w gapStep m 3 (stepWrites q xs.length) (GapInv xs q (xs.min ne) (i+1)) := by
  have wx := (le_costBits (word_mem hi)).trans width
  have wy := (le_costBits (List.min_mem ne)).trans width
  have op := Build.sub_run (m := m) r[25] r[24] r[26] h.room (E := stepWrites q xs.length)
    (by simp) (val ▸ data_word wx) (inv.1 ▸ data_word wy)
  change Build.Trace w _ _ _ (m.update 25 (m 24 - m 26)) 1 at op
  rw [val, inv.1] at op
  apply (extend_run h hi dst idx inv.2 op (diff_width wx wy)).result
  exact fun _ _ out => ⟨out.2.1.trans inv.1, out.2.2⟩

/-- The minimum, descriptors, input and order-preserving gap array after execution. -/
structure GapResult (p q : ℕ) (xs : List ℤ) (ne : xs ≠ []) (u : Memory) : Prop where
  desc : Descriptor u p q xs.length
  source : WordsAt u p xs
  output : WordsAt u q (encode (gaps xs ne))
  minimum : u 26 = xs.min ne
  done : Cursor xs.length 0 u

namespace GapResult

variable {ne : xs ≠ []}

theorem cell (r : GapResult p q xs ne u) (hi : i < xs.length) :
    u (q+i) = xs[i] - xs.min ne := by
  have out := r.output
  rw [encode_gaps] at out
  rw [wordsAt_get out i (by simpa using hi), List.getElem_map]

theorem nonnegative (r : GapResult p q xs ne u) (hi : i < xs.length) : 0 ≤ u (q+i) := by
  rw [r.cell hi]
  exact sub_nonneg.mpr (List.min_le_of_mem (List.getElem_mem hi))

theorem ties (r : GapResult p q xs ne u) (hi : i < xs.length) (hj : j < xs.length) :
    u (q+i) = u (q+j) ↔ xs[i] = xs[j] := by
  rw [r.cell hi, r.cell hj]
  omega

theorem order (r : GapResult p q xs ne u) (hi : i < xs.length) (hj : j < xs.length) :
    u (q+i) < u (q+j) ↔ xs[i] < xs[j] := by
  rw [r.cell hi, r.cell hj]
  omega

theorem zero_iff (r : GapResult p q xs ne u) (hi : i < xs.length) :
    u (q+i) = 0 ↔ xs[i] = u 26 := by
  rw [r.cell hi, r.minimum, sub_eq_zero]

theorem has_zero (r : GapResult p q xs ne u) : ∃ i < xs.length, u (q+i) = 0 := by
  obtain ⟨a, ha, eq⟩ := List.mem_iff_getElem.mp (List.min_mem ne)
  exact ⟨a, ha, (r.zero_iff ha).mpr (eq.trans r.minimum.symm)⟩

end GapResult

/-- One subtraction pass with a previously computed minimum. -/
theorem subtract_run (ne : xs ≠ []) (h : Layout w p q xs.length)
    (d : Descriptor m p q xs.length) (src : WordsAt m p xs) (width : costBits xs ≤ w.width)
    (seed : m 26 = xs.min ne) :
    Runs w subtractText m (subtractCost xs.length) (writes q xs.length) (GapResult p q xs ne) := by
  have wide : ∀ i < xs.length, bits (word xs i) ≤ (w.env 0).width :=
    fun _ hi => data_word ((le_costBits (word_mem hi)).trans width)
  have init : GapInv xs q (xs.min ne) 0 m := ⟨seed, fun _ ha => by omega⟩
  have pass := scan_run (step := gapStep) (t := 3) h le_rfl d (table_words src) wide init
    (gap_stable xs h.dst _) (fun _ hi _ => gap_round ne h width hi)
  have cost : subtractCost xs.length = scanCost xs.length 3 := by
    unfold subtractCost scanCost
    omega
  rw [cost]
  apply pass.result
  rintro v f ⟨done, μ, tab⟩
  refine ⟨h.desc f d, h.words le_rfl f src, ?_, μ, done⟩
  rw [encode_gaps]
  apply tab.words (by simp)
  intro a ha
  rw [List.getElem_map, word_eq (by simpa using ha)]

/-- End-to-end signed preprocessing. The entry hypotheses name no candidate minimum.
The first pass writes only scratch and control. The second produces all gaps. -/
theorem gap_run (ne : xs ≠ []) (h : Layout w p q xs.length)
    (d : Descriptor m p q xs.length) (src : WordsAt m p xs) (width : costBits xs ≤ w.width) :
    Runs w gapText m (gapCost xs.length) (writes q xs.length) (GapResult p q xs ne) := by
  have subset : writes q 0 ⊆ writes q xs.length := by
    intro a ha
    rw [mem_writes] at ha ⊢
    omega
  have first := (minimum_run ne h d src width).mono subset le_rfl (fun _ _ a => a)
  rw [gapCost_eq]
  apply first.seq_same
  rintro v _ ⟨seed, desc, input⟩
  exact subtract_run ne h desc input width seed

end CVPRelease.Prefix
