import ExactCVP.ReleaseFlexBucketResident

/-!
# Physical occurrence order and the two-column payload

A count is visible on both branches. Only a positive success flag authorizes
reading that many pairs. The ID decoder used by the next stage sees the
very same sequence, without a permutation or a distinctness hypothesis.
-/

namespace CVPRelease.FlexBucket

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot Pilot.R.Check

/-- Interpret the physical success bit as an overflow test. -/
def overflow (m : Memory) : Bool := decide (m 215 = 0)

variable {u n k : ℕ}

namespace Batch

/-- A row of the materializer's ID table is an emitted pair of source positions. -/
def ids (I : Batch u n k) : LabelMaterial.Pairs I.emitted u :=
  fun i => I.result.get (Fin.cast I.result_length.symm i)

theorem ids_list (I : Batch u n k) : List.ofFn I.ids = I.result := by
  apply List.ext_getElem
  · rw [List.length_ofFn, result_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

namespace Answer
variable {I : Batch u n k} {m : Memory} (d : I.Answer m)
include d

theorem words :
    readWords m = (decide (I.K ≤ I.Q), I.K, I.result.map positions) := by
  obtain ⟨p,c,f,xs⟩ := d
  have len := I.result_length
  by_cases ok : I.K ≤ I.Q
  · rw [emitted, ite_eq_left ok] at len
    simpa [readWords, p, c, f, ok, len] using
      congrArg (fun ps => (true, I.K, ps)) (readPairs_eq xs)
  · simp [readWords, c, f, ok, result]

theorem overflow_eq : overflow m = decide (I.Q < I.K) := by
  rw [overflow, d.2.2.1]
  by_cases ok : I.K ≤ I.Q
  · simp [ok, Nat.not_lt.mpr ok]
  · simp [ok, Nat.lt_of_not_ge ok]

theorem readPayload_map {α : Type*} (v : Fin u → α) :
    readPayload v m = I.result.map (fun p => (v p.1, v p.2)) := by
  unfold readPayload
  rw [d.words]
  simp only [List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  simp [positions]

theorem words_length : (readWords m).2.2.length = I.emitted := by
  rw [d.words]
  exact (List.length_map ..).trans I.result_length

theorem words_spec : (readWords m).2.2.Nodup ∧
    ∀ i j : Fin u, (i.val,j.val) ∈ (readWords m).2.2 ↔
      I.K ≤ I.Q ∧ I.f i ^^^ I.f j = B.mask I.e := by
  rw [d.words]
  refine ⟨I.result_spec.1.map positions_injective, fun i j => ?_⟩
  change positions (i,j) ∈ I.result.map positions ↔ _
  exact (List.mem_map_of_injective positions_injective).trans (I.result_spec.2.2 i j)

theorem ids_at : LabelMaterial.IdsAt m I.out I.ids := by
  intro i
  rw [Nat.mul_comm i.val 2]
  exact d.2.2.2 (Fin.cast I.result_length.symm i)

theorem in_range : LabelMaterial.InRange m I.out I.emitted u := by
  intro i
  obtain ⟨a,b⟩ := d.ids_at i
  rw [a,b]
  have := (I.ids i).1.isLt
  have := (I.ids i).2.isLt
  omega

theorem read_ids (valid : LabelMaterial.InRange m I.out I.emitted u) :
    LabelMaterial.readIds m I.out I.emitted u valid = I.ids := by
  funext i
  obtain ⟨a,b⟩ := d.ids_at i
  apply Prod.ext <;> apply Fin.ext <;> simp [LabelMaterial.readIds, a, b]

theorem id_words :
    WordsAt m I.out (zm (Matrix.of (LabelMaterial.idTable I.ids))) := by
  rw [← Edge.tableAt_iff_words]
  intro i j
  fin_cases j
  · exact (d.ids_at i).1
  · exact (d.ids_at i).2

/-- The caller can install the gathering registers after return. Only
the two words of each emitted pair must be preserved across that setup. -/
theorem gather_input {b : LabelMaterial.Bases} {s : Memory} {A : Split.IntTable u n}
    {h : Fin n → ℤ} (base : b.ids = I.out) (args : LabelMaterial.GatherArgs b I.emitted n s)
    (rows : Edge.TableAt s b.rows A) (shift : Edge.RowAt s b.shift h)
    (keep : ∀ a, I.out ≤ a → a < I.out+2*I.emitted → s a = m a) :
    LabelMaterial.Input b A h I.ids s := by
  refine ⟨args, rows, shift, ?_⟩
  rw [base]
  intro i
  exact ⟨(keep _ (by omega) (by omega)).trans (d.ids_at i).1,
    (keep _ (by omega) (by omega)).trans (d.ids_at i).2⟩

theorem widths (good : R.Good u k) :
    bits (m 214) ≤ 2*(k+1) ∧ bits (m 215) ≤ 1 ∧
      ∀ i : Fin I.emitted, bits (m (I.out+i.val*2)) ≤ k+1 ∧
        bits (m (I.out+i.val*2+1)) ≤ k+1 := by
  rw [d.2.1, d.2.2.1]
  refine ⟨Nat.size_le.mpr (I.K_le.trans_lt good.count_width), ?_, ?_⟩
  · split <;> decide
  · intro i
    rw [(d.ids_at i).1, (d.ids_at i).2]
    exact ⟨Nat.size_le.mpr ((I.ids i).1.isLt.trans good.id_width),
      Nat.size_le.mpr ((I.ids i).2.isLt.trans good.id_width)⟩

end Answer
end Batch

#print axioms overflow
#print axioms Batch.Answer.words
#print axioms Batch.Answer.overflow_eq
#print axioms Batch.Answer.readPayload_map
#print axioms Batch.Answer.words_spec
#print axioms Batch.Answer.read_ids
#print axioms Batch.Answer.id_words
#print axioms Batch.Answer.gather_input
#print axioms Batch.Answer.widths

end CVPRelease.FlexBucket
