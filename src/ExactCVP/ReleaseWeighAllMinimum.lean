import ExactCVP.ReleaseWeighAllCompare

/-!
# First pass over the resident array

A nonempty processed prefix has a least element and the machine holds
both fields of one such element. This includes the first singleton prefix.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

def minimumText : Text := scan minStep

def minWrites : Finset ℕ := walkWrites ∪ testWrites

@[simp] theorem mem_minWrites {k : ℕ} :
    k ∈ minWrites ↔ (32 ≤ k ∧ k < 37) ∨ (213 ≤ k ∧ k < 217) ∨
      k = 20 ∨ k = 21 ∨ k = 256 := by
  simp only [minWrites, Finset.mem_union, mem_walkWrites, testWrites, Finset.mem_insert,
    Finset.mem_singleton]
  omega

variable {W : Window} {a N w : ℕ} {m : Memory} {v : Fin N → Fraction}

theorem test_preserves (high : 257 < a) : Preserves a N testWrites := by
  constructor
  · simp [testWrites]
  · simp [testWrites]
  · intro k lo _
    simp only [testWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro k lo hi
    simp only [testWrites, Finset.mem_insert, Finset.mem_singleton]
    omega

def MinInv (v : Fin N → Fraction) (i : ℕ) (m : Memory) : Prop :=
  0 < i → ∃ j : Fin N, j.val < i ∧ Best (v j) m ∧ ∀ l : Fin N, l.val < i → values v j ≤ values v l

theorem min_stable (v : Fin N → Fraction) : Stable (MinInv v) := by
  intro i m u fr h hi
  obtain ⟨j, hj, old, lower⟩ := h hi
  exact ⟨j, hj, ⟨(fr 215 (by simp)).trans old.num, (fr 216 (by simp)).trans old.den⟩, lower⟩

theorem min_round (s : Segment W a N) (wide : 2*w+1 ≤ (W.env 0).width)
    (hv : ∀ i, fieldBits (v i) ≤ w) (i : Fin N) (idx : m 33 = (i.val : ℤ))
    (score : Score (v i) m) (inv : MinInv v i.val m) :
    Runs W minStep m 8 testWrites (MinInv v (i.val+1)) := by
  by_cases first : i.val = 0
  · have zero : m 33 = 0 := by simp [idx, first]
    apply (seed_run s.room zero score ((hv i).trans (by omega))).result
    intro u _ best _
    refine ⟨i, Nat.lt_succ_self _, best, ?_⟩
    intro l hl
    have eq : l = i := Fin.ext (by omega)
    rw [eq]
  · obtain ⟨j, hj, old, lower⟩ := inv (Nat.pos_of_ne_zero first)
    have on : 0 < m 33 := by rw [idx]; omega
    have wi : bits (m 33) ≤ (W.env 0).width := by
      rw [idx]
      exact address_word (i.isLt.le.trans s.count)
    apply (later_run s.room wide on wi score old (hv i) (hv j)).result
    intro u _ best _
    have all (l : Fin N) (hl : l.val < i.val + 1) : min (values v j) (values v i) ≤ values v l := by
      by_cases h : l.val = i.val
      · rw [Fin.ext h]
        exact min_le_right ..
      · exact (min_le_left ..).trans (lower l (by omega))
    by_cases lt : (v i).value < (v j).value
    · rw [ite_eq_left lt] at best
      rw [min_eq_right (show values v i ≤ values v j from lt.le)] at all
      exact ⟨i, Nat.lt_succ_self _, best, all⟩
    · rw [ite_eq_right lt] at best
      rw [min_eq_left (show values v j ≤ values v i from le_of_not_gt lt)] at all
      exact ⟨j, by omega, best, all⟩

/-- The pair is an actual resident pair attaining the least rational value. -/
def Observed (v : Fin N → Fraction) (hN : 0 < N) (m : Memory) : Prop :=
  ∃ i, Best (v i) m ∧ (v i).value = minimum (values v) hN

theorem MinInv.final (hN : 0 < N) (inv : MinInv v N m) : Observed v hN m := by
  obtain ⟨j, _, best, lower⟩ := inv hN
  obtain ⟨least, i, eq⟩ := Suffix.minimum_spec (values v) hN
  have same : minimum (values v) hN = values v j := le_antisymm (least j) (eq.symm ▸ lower i i.isLt)
  exact ⟨j, best, same.symm⟩

/-- Only the source descriptor and its interleaved words are required.
The entire high memory is preserved, even at intermediate steps. -/
theorem minimum_run (s : Segment W a N) (src : Source m a v)
    (hN : 0 < N) (hv : ∀ i, fieldBits (v i) ≤ w) (wide : 2*w+1 ≤ (W.env 0).width) :
    Runs W minimumText m (18*N+6) minWrites
      (fun u => Source u a v ∧ Observed v hN u) := by
  have keep : Preserves a N testWrites := test_preserves s.high
  have init : MinInv v 0 m := fun h => False.elim (Nat.not_lt_zero _ h)
  have pass := scan_run (k := 8) (body := minStep) s src
    (fun i => (hv i).trans (by omega)) keep init (min_stable v)
    (fun i _ => min_round s wide hv i)
  apply pass.mono (Finset.Subset.refl _) (by unfold scanCost; omega)
  exact fun _ fr out => ⟨src.frame s.high keep fr, out.2.final hN⟩

#print axioms minimumText
#print axioms minimum_run

end CVPRelease.WeighAll
