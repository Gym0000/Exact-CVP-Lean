import ExactCVP.ReleaseFlexBucketOrder

/-! # Exact header, occurrence stream, and materializer interface for signed rows -/

namespace CVPRelease.FlexBucket

open CVP.Recombination (Draw)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot Pilot.R.Check

variable {n k : ℕ} {φ : Draw k n} {xs : List (Coeff n)} {p Q : ℕ} {s : Memory}

/-- The postcondition keeps the exact full length on failure. All three
payload views refer to the same physical words at the indicated address. -/
structure Result (p Q : ℕ) (φ : Draw k n) (xs : List (Coeff n)) (s : Memory) : Prop where
  answer : (request p Q φ xs).Answer s
  count : s 214 = ((TileRows.hashPairs φ xs).length : ℤ)
  flag : s 215 = if (TileRows.hashPairs φ xs).length ≤ Q then 1 else 0
  exceeded : overflow s = decide (Q < (TileRows.hashPairs φ xs).length)
  pairs : B.PairsAt s (request p Q φ xs).out (selected Q φ xs)
  words : readWords s = (decide ((TileRows.hashPairs φ xs).length ≤ Q),
    (TileRows.hashPairs φ xs).length, (selected Q φ xs).map positions)
  values : readPayload xs.get s = payload Q φ xs
  ids : LabelMaterial.IdsAt s (request p Q φ xs).out (pairedIDs Q φ xs)
  valid : LabelMaterial.InRange s (request p Q φ xs).out (emitted Q φ xs) xs.length

theorem result_of_answer (a : (request p Q φ xs).Answer s) : Result p Q φ xs s := by
  have ps : B.PairsAt s (request p Q φ xs).out (selected Q φ xs) := by
    rw [← result_eq p]
    exact a.2.2.2
  refine ⟨a, ?_, ?_, ?_, ps, ?_, ?_, ?_, ?_⟩
  · rw [a.2.1, K_eq_length]
  · rw [a.2.2.1, K_eq_length]
    rfl
  · rw [a.overflow_eq, K_eq_length]
    rfl
  · rw [a.words, K_eq_length, result_eq]
    rfl
  · rw [a.readPayload_map, result_eq, selected_map]
  · intro i
    rw [Nat.mul_comm i.val 2]
    exact ps (Fin.cast (selected_length Q φ xs).symm i)
  · rw [← emitted_eq p]
    exact a.in_range

namespace Result
variable (d : Result p Q φ xs s)
include d

theorem raw_ids : readPairs s (request p Q φ xs).out (emitted Q φ xs) =
    (selected Q φ xs).map positions := by
  rw [← selected_length]
  exact readPairs_eq d.pairs

theorem read_ids :
    LabelMaterial.readIds s (request p Q φ xs).out (emitted Q φ xs) xs.length d.valid =
      pairedIDs Q φ xs := by
  funext i
  obtain ⟨a,b⟩ := d.ids i
  apply Prod.ext <;> apply Fin.ext <;> simp [LabelMaterial.readIds, a, b]

theorem material_values :
    (List.ofFn (LabelMaterial.readIds s (request p Q φ xs).out (emitted Q φ xs)
        xs.length d.valid)).map (fun ij => (xs.get ij.1, xs.get ij.2)) = payload Q φ xs := by
  rw [d.read_ids, pairedIDs_payload]

theorem material_words :
    WordsAt s (request p Q φ xs).out (zm (Matrix.of (LabelMaterial.idTable (pairedIDs Q φ xs)))) := by
  rw [← Edge.tableAt_iff_words]
  intro i j
  fin_cases j
  · exact (d.ids i).1
  · exact (d.ids i).2

/-- After the caller sets up the other operands and registers, this array
serves directly as the ID input of the gathering pass. -/
theorem gather_input {b : LabelMaterial.Bases} {m : Memory} {h : Fin n → ℤ}
    (base : b.ids = (request p Q φ xs).out)
    (args : LabelMaterial.GatherArgs b (emitted Q φ xs) n m)
    (rows : Edge.TableAt m b.rows xs.get) (shift : Edge.RowAt m b.shift h)
    (keep : ∀ a, b.ids ≤ a → a < b.ids+2*emitted Q φ xs → m a = s a) :
    LabelMaterial.Input b xs.get h (pairedIDs Q φ xs) m := by
  have ps := d.ids
  rw [← base] at ps
  refine ⟨args, rows, shift, fun i => ?_⟩
  exact ⟨(keep _ (by omega) (by omega)).trans (ps i).1,
    (keep _ (by omega) (by omega)).trans (ps i).2⟩

theorem accept (ok : (TileRows.hashPairs φ xs).length ≤ Q) :
    s 215 = 1 ∧ overflow s = false ∧
    readWords s = (true, (TileRows.hashPairs φ xs).length, (stable φ xs).map positions) ∧
    B.PairsAt s (request p Q φ xs).out (stable φ xs) ∧
    readPayload xs.get s = TileRows.hashPairs φ xs := by
  have ps := d.pairs
  rw [selected, ite_eq_left ok] at ps
  simp only [d.flag, ok, ↓reduceIte, d.exceeded, Nat.not_lt.mpr ok, decide_false, d.words,
    decide_true, selected, d.values, payload, ps, and_self]

theorem reject (excess : Q < (TileRows.hashPairs φ xs).length) :
    s 215 = 0 ∧ overflow s = true ∧
    readWords s = (false, (TileRows.hashPairs φ xs).length, []) ∧
    readPayload xs.get s = [] ∧ emitted Q φ xs = 0 := by
  simp [d.flag, d.exceeded, d.words, d.values, selected, payload, emitted, excess, Nat.not_le.mpr excess]

theorem equality (eq : (TileRows.hashPairs φ xs).length = Q) :
    s 214 = (Q:ℤ) ∧ s 215 = 1 ∧ overflow s = false ∧
    readWords s = (true, Q, (stable φ xs).map positions) ∧
    B.PairsAt s (request p Q φ xs).out (stable φ xs) ∧
    readPayload xs.get s = TileRows.hashPairs φ xs := by
  have h := d.accept eq.le
  rw [eq] at h
  exact ⟨by rw [d.count, eq], h⟩

end Result

#print axioms result_of_answer
#print axioms Result.raw_ids
#print axioms Result.material_values
#print axioms Result.material_words
#print axioms Result.gather_input
#print axioms Result.accept
#print axioms Result.reject
#print axioms Result.equality

end CVPRelease.FlexBucket
