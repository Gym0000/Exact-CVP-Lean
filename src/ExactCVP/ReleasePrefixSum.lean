import ExactCVP.ReleasePrefixData

/-!
Inclusive integer prefix sums. The total is data, with its own bit bound independent
of the source and destination addresses. No part of the table is expanded into tickets.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Prefix

/-- A natural array uses one signed machine word per entry. -/
def encode (ws : List ℕ) : List ℤ := ws.map Int.ofNat

@[simp] theorem length_encode (ws : List ℕ) : (encode ws).length = ws.length :=
  List.length_map _

/-- Sum of the first `i` weights, before processing weight `i`. -/
def mass (ws : List ℕ) (i : ℕ) := (ws.take i).sum

/-- The output has exactly one cell per input, including zero weights. -/
def cumulative (ws : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin ws.length => mass ws (i.val+1)

@[simp] theorem length_cumulative (ws : List ℕ) : (cumulative ws).length = ws.length :=
  List.length_ofFn

variable {ws : List ℕ} {i b : ℕ}

theorem cumulative_get (hi : i < (cumulative ws).length) :
    (cumulative ws)[i] = (ws.take (i+1)).sum := by
  simp only [cumulative, List.getElem_ofFn, mass]

theorem mass_succ (hi : i < ws.length) : mass ws (i+1) = mass ws i + ws[i] := by
  unfold mass
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]

@[simp] theorem mass_zero (ws : List ℕ) : mass ws 0 = 0 := by simp [mass]

@[simp] theorem mass_length (ws : List ℕ) : mass ws ws.length = ws.sum := by simp [mass]

theorem word_encode (hi : i < ws.length) : word (encode ws) i = (ws[i] : ℤ) := by
  rw [word_eq (by simpa using hi)]
  simp [encode]

/-- The inclusive sums and total fit without any assumption relating mass to capacity. -/
theorem mass_bits (bounded : ∀ a ∈ ws, a < 2^b) (i : ℕ) :
    bits (mass ws i : ℤ) ≤ b + addressBits ws.length := by
  have limit := (ws.take i).sum_le_length_nsmul (2^b)
    (fun a ha => (bounded a (List.mem_of_mem_take ha)).le)
  have cap : ws.length < 2 ^ addressBits ws.length := Nat.size_le.mp le_rfl
  change (mass ws i).size ≤ _
  apply Nat.size_le.mpr
  rw [pow_add, Nat.mul_comm]
  have short : (ws.take i).length ≤ ws.length := by simp
  exact lt_of_le_of_lt limit (Nat.mul_lt_mul_of_pos_right (short.trans_lt cap) (by positivity))

theorem total_bits (bounded : ∀ a ∈ ws, a < 2^b) :
    bits (ws.sum : ℤ) ≤ b + addressBits ws.length := by
  simpa using mass_bits bounded ws.length

/-- Register 25 accumulates and is stored after the addition. -/
def sumStep : Text := .seq (.atom (.add r[25] r[25] r[24])) publish

/-- Zero the total, then read and write each array once. -/
def prefixText : Text := .seq (.atom (.const r[25] 0)) (scan sumStep)

theorem prefix_clean : coinFree (lowered prefixText) = true := rfl

/-- Exact step budget for setup, one pass and exit. -/
def prefixCost (n : ℕ) := 10*n + 7

/-- Retain register 26, so a previous minimum can survive a later prefix build. -/
def SumInv (ws : List ℕ) (q : ℕ) (saved : ℤ) (i : ℕ) (m : Memory) : Prop :=
  m 25 = (mass ws i : ℤ) ∧ m 26 = saved ∧ Table m q i (fun a => (mass ws (a+1) : ℤ))

variable {w : Window} {m : Memory} {p q : ℕ}

theorem Layout.mass_width (h : Layout w p q ws.length) (bounded : ∀ a ∈ ws, a < 2^b)
    (width : b ≤ w.width) (i : ℕ) : bits (mass ws i : ℤ) ≤ (w.env 0).width := by
  have le : addressBits ws.length ≤ addressBits w.hi := Nat.size_le_size h.count
  apply (mass_bits bounded i).trans
  simp only [Window.env, Nat.max_zero]
  omega

theorem sum_stable (ws : List ℕ) (hq : 257 < q) (saved : ℤ) : Stable (SumInv ws q saved) := by
  rintro i a u f ⟨acc, old, tab⟩
  exact ⟨(f 25 (by simp)).trans acc, (f 26 (by simp)).trans old, tab.cursor hq f⟩

theorem sum_round {saved : ℤ} (h : Layout w p q ws.length) (bounded : ∀ a ∈ ws, a < 2^b)
    (width : b ≤ w.width) (hi : i < ws.length)
    (dst : m 201 = (q : ℤ)) (idx : m 21 = (i : ℤ)) (val : m 24 = word (encode ws) i)
    (inv : SumInv ws q saved i m) :
    Runs w sumStep m 3 (stepWrites q ws.length) (SumInv ws q saved (i+1)) := by
  have acc := inv.1
  have x := val.trans (word_encode hi)
  have wx : bits (m 24) ≤ (w.env 0).width := by
    rw [x]
    exact data_word ((Nat.size_le.mpr (bounded _ (List.getElem_mem hi))).trans width)
  have wa : bits (m 25) ≤ (w.env 0).width := by
    rw [acc]
    exact h.mass_width bounded width i
  have op := Build.add_run (m := m) r[25] r[25] r[24] h.room (E := stepWrites q ws.length)
    (by simp) wa wx
  change Build.Trace w _ _ _ (m.update 25 (m 25 + m 24)) 1 at op
  rw [acc, x, ← Nat.cast_add, ← mass_succ hi] at op
  apply (extend_run h hi dst idx inv.2.2 op (h.mass_width bounded width (i+1))).result
  exact fun _ _ out => ⟨out.1, out.2.1.trans inv.2.1, out.2.2⟩

/-- The descriptor and input survive. The total is in 25, and the previous word
in 26 survives regardless of its width or meaning. -/
structure PrefixResult (m : Memory) (p q : ℕ) (ws : List ℕ) (u : Memory) : Prop where
  desc : Descriptor u p q ws.length
  source : WordsAt u p (encode ws)
  output : WordsAt u q (encode (cumulative ws))
  total : u 25 = (ws.sum : ℤ)
  saved : u 26 = m 26
  done : Cursor ws.length 0 u

theorem PrefixResult.cell {u : Memory} (r : PrefixResult m p q ws u) (hi : i < ws.length) :
    u (q+i) = ((ws.take (i+1)).sum : ℤ) := by
  have hi' : i < (encode (cumulative ws)).length := by simpa using hi
  rw [wordsAt_get r.output i hi']
  simp [encode, cumulative_get]

/-- Relocatable projection table construction. Even the empty pass is valid.
The word budget supplied by the caller need only cover one input weight.
The machine envelope already includes address bits for the running sum. -/
theorem prefix_run (h : Layout w p q ws.length) (d : Descriptor m p q ws.length)
    (src : WordsAt m p (encode ws)) (bounded : ∀ a ∈ ws, a < 2^b) (width : b ≤ w.width) :
    Runs w prefixText m (prefixCost ws.length) (writes q ws.length) (PrefixResult m p q ws) := by
  have srcTable : Table m p ws.length (word (encode ws)) := by
    simpa only [length_encode] using table_words src
  have wide : ∀ i < ws.length, bits (word (encode ws) i) ≤ (w.env 0).width := by
    intro i hi
    rw [word_encode hi]
    exact data_word ((Nat.size_le.mpr (bounded _ (List.getElem_mem hi))).trans width)
  have zero := Build.const_run (m := m) r[25] 0 h.room (E := writes q ws.length)
    (by simp) (Nat.zero_le _)
  let v := m.update 25 0
  have fv : SameOutside (writes q ws.length) m v := zero.frame
  have init : SumInv ws q (m 26) 0 v := by
    refine ⟨by simp [v], by simp [v, Finsupp.update_apply], ?_⟩
    intro a ha
    omega
  have read : Table v p ws.length (word (encode ws)) :=
    fun i hi => (h.source le_rfl fv hi).trans (srcTable i hi)
  have pass := scan_run (step := sumStep) (t := 3) h le_rfl (h.desc fv d) read wide
    init (sum_stable ws h.dst _) (fun _ hi _ => sum_round h bounded width hi)
  have cost : prefixCost ws.length = 1 + scanCost ws.length 3 := by
    unfold prefixCost scanCost
    omega
  rw [cost]
  have first : Runs w (.atom (.const r[25] 0)) m 1 (writes q ws.length) (fun a => a = v) :=
    ⟨v, 1, zero.steps, le_rfl, rfl, fv, zero.writes⟩
  apply first.seq_same
  rintro _ _ rfl
  apply pass.result
  rintro u f ⟨done, acc, saved, tab⟩
  have frame := fv.trans f
  refine ⟨h.desc frame d, ?_, ?_, by simpa using acc, saved, done⟩
  · intro j
    exact (h.source le_rfl frame (i := j.val) (by simpa using j.isLt)).trans (src j)
  · apply tab.words (by simp)
    intro a ha
    simp only [encode, List.getElem_map, cumulative, List.getElem_ofFn, Int.ofNat_eq_natCast]

end CVPRelease.Prefix
