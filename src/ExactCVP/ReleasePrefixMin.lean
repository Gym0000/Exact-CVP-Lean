import ExactCVP.ReleasePrefixData

/-!
Find the minimum of arbitrary signed costs in RAM. One physical load seeds
register 26 with the first cost. The uniform scan includes index zero, so
the first comparison is an equality. Both the seed and the comparison are charged.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Prefix

/-- A finite width for any signed input, including negative costs of large magnitude. -/
def costBits (xs : List ℤ) : ℕ := xs.foldr (fun x b => max (bits x) b) 0

theorem le_costBits {xs : List ℤ} {x : ℤ} (hx : x ∈ xs) : bits x ≤ costBits xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    change bits x ≤ max (bits a) (costBits xs)
    rcases List.mem_cons.mp hx with eq | h
    · exact eq.symm ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right ..)

/-- Update the running minimum iff the signed difference in 27 is positive. -/
def chooseMin : Text :=
  .ifPos r[27] (.atom (.sub r[26] r[26] r[27])) .skip

def minStep : Text := .seq (.atom (.sub r[27] r[26] r[24])) chooseMin

/-- Read the seed indirectly from the input. No sentinel or preloaded minimum is needed. -/
def minimumText : Text := .seq (.atom (.load r[26] r[200])) (scan minStep)

theorem minimum_clean : coinFree (lowered minimumText) = true := rfl

/-- The nonpositive arm takes three instructions, including the control transfer. -/
def minimumCost (n : ℕ) := 11*n + 7

variable {w : Window} {m : Memory} {p q n i : ℕ} {xs : List ℤ}

theorem diff_width {x y : ℤ} (hx : bits x ≤ w.width) (hy : bits y ≤ w.width) :
    bits (x-y) ≤ (w.env 0).width := by
  apply (bits_sub_bound x y hx hy).trans
  simp only [Window.env]
  omega

theorem choose_run (q : ℕ) (room : ctl < w.hi)
    (diff : m 27 = m 26 - m 24) (wx : bits (m 26) ≤ w.width) (wy : bits (m 24) ≤ w.width) :
    Runs w chooseMin m 3 (stepWrites q 0) (fun u => u 26 = min (m 26) (m 24)) := by
  have wd : bits (m 27) ≤ (w.env 0).width := by rw [diff]; exact diff_width wx wy
  by_cases pos : 0 < m 27
  · have op := Build.sub_run (m := m) r[26] r[26] r[27] room (E := stepWrites q 0)
      (by simp) (data_word wx) wd
    have t := op.ifPos (r := r[27]) (b := .skip) pos room wd
    refine ⟨_, _, t.steps, by decide, ?_, t.frame, t.writes⟩
    change (m.update 26 (m 26 - m 27)) 26 = _
    simp [min_eq_right (show m 24 ≤ m 26 by omega)]
    omega
  · have ctrl : ctl ∈ stepWrites q 0 := by rw [mem_stepWrites]; exact .inr (.inl rfl)
    have t := (Build.Trace.skip w (stepWrites q 0) m).ifNonpos (r := r[27])
      (a := .atom (.sub r[26] r[26] r[27])) pos room wd ctrl
    refine ⟨_, _, t.steps, le_rfl, ?_, t.frame, t.writes⟩
    rw [min_eq_left (by omega)]
    simp [Finsupp.update_apply, show ctl = 256 from rfl]

theorem minStep_run (q : ℕ) (room : ctl < w.hi)
    (wx : bits (m 26) ≤ w.width) (wy : bits (m 24) ≤ w.width) :
    Runs w minStep m 4 (stepWrites q 0) (fun u => u 26 = min (m 26) (m 24)) := by
  have op := Build.sub_run (m := m) r[27] r[26] r[24] room (E := stepWrites q 0)
    (by simp) (data_word wx) (data_word wy)
  let v := m.update 27 (m 26 - m 24)
  have first : Runs w (.atom (.sub r[27] r[26] r[24])) m 1 (stepWrites q 0)
      (fun a => a = v) := ⟨_, _, op.steps, le_rfl, rfl, op.frame, op.writes⟩
  have fx : v 26 = m 26 := by simp [v, Finsupp.update_apply]
  have fy : v 24 = m 24 := by simp [v, Finsupp.update_apply]
  apply first.seq_same (j := 3)
  rintro _ _ rfl
  apply (choose_run (m := v) q room (by rw [fx, fy]; simp [v]) (fx ▸ wx) (fy ▸ wy)).result
  exact fun _ _ hv => by rwa [fx, fy] at hv

/-- The seed or a previously seen cost, no larger than any processed word. -/
def MinInv (xs : List ℤ) (i : ℕ) (m : Memory) : Prop :=
  m 26 ∈ xs ∧ ∀ a < i, m 26 ≤ word xs a

theorem min_stable (xs : List ℤ) : Stable (MinInv xs) := by
  intro i a u f k
  unfold MinInv at *
  rwa [f 26 (by simp)]

theorem min_round (h : Layout w p q xs.length) (width : costBits xs ≤ w.width)
    (hi : i < xs.length) (val : m 24 = word xs i) (inv : MinInv xs i m) :
    Runs w minStep m 4 (stepWrites q 0) (MinInv xs (i+1)) := by
  have mem : m 24 ∈ xs := val.symm ▸ word_mem hi
  apply (minStep_run q h.room ((le_costBits inv.1).trans width) ((le_costBits mem).trans width)).result
  intro u _ hu
  unfold MinInv
  rw [hu]
  constructor
  · rcases le_total (m 26) (m 24) with le | le
    · rw [min_eq_left le]
      exact inv.1
    · rwa [min_eq_right le]
  · intro a ha
    by_cases eq : a = i
    · rw [eq, ← val]
      exact min_le_right ..
    · exact (min_le_left ..).trans (inv.2 a (by omega))

theorem MinInv.final (ne : xs ≠ []) (inv : MinInv xs xs.length m) : m 26 = xs.min ne := by
  symm
  apply (List.min_eq_iff ne).mpr
  refine ⟨inv.1, ?_⟩
  intro y hy
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hy
  simpa only [word_eq ha] using inv.2 a ha

/-- This pass touches no array cells on writes. In particular even the old
destination contents are preserved. -/
theorem minimum_run (ne : xs ≠ []) (h : Layout w p q xs.length)
    (d : Descriptor m p q xs.length) (src : WordsAt m p xs) (width : costBits xs ≤ w.width) :
    Runs w minimumText m (minimumCost xs.length) (writes q 0)
      (fun u => u 26 = xs.min ne ∧ Descriptor u p q xs.length ∧ WordsAt u p xs) := by
  have pos : 0 < xs.length := List.length_pos_iff.mpr ne
  have seed : m p ∈ xs := by
    have eq : m p = word xs 0 := by simpa using table_words src 0 pos
    rw [eq]
    exact word_mem pos
  have top := h.readEnd
  have load := Build.load_run (m := m) r[26] r[200] p h.room (E := writes q 0)
    (by simp) d.src (by omega) (data_word ((le_costBits seed).trans width))
  let v := m.update 26 (m p)
  have first : Runs w (.atom (.load r[26] r[200])) m 1 (writes q 0) (fun a => a = v) :=
    ⟨_, _, load.steps, le_rfl, rfl, load.frame, load.writes⟩
  have fv : SameOutside (writes q 0) m v := load.frame
  have init : MinInv xs 0 v := ⟨by simpa [v] using seed, fun _ ha => by omega⟩
  have wide : ∀ i < xs.length, bits (word xs i) ≤ (w.env 0).width :=
    fun _ hi => data_word ((le_costBits (word_mem hi)).trans width)
  have pass := scan_run (step := minStep) (t := 4) h (Nat.zero_le _) (h.desc fv d)
    (table_words (h.words (Nat.zero_le _) fv src)) wide init (min_stable xs)
    (fun _ hi _ _ _ => min_round h width hi)
  have cost : minimumCost xs.length = 1 + scanCost xs.length 4 := by
    unfold minimumCost scanCost
    omega
  rw [cost]
  apply first.seq_same
  rintro _ _ rfl
  apply pass.result
  intro u f out
  have frame := fv.trans f
  exact ⟨out.2.final ne, h.desc frame d, h.words (Nat.zero_le _) frame src⟩

end CVPRelease.Prefix
