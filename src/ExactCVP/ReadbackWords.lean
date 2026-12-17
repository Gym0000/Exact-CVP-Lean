import ExactCVP.Base
import ExactCVP.Resident

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R.Check

variable {u n k : ℕ}

/-- Both coordinates are original zero-based positions. -/
def positions (p : Fin u × Fin u) : ℕ × ℕ := (p.1.val, p.2.val)

theorem positions_injective : Function.Injective (@positions u) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- Two consecutive words per pair, in precisely the order of the stores. -/
def readPairs (m : Memory) (p count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun i => ((m (p+2*i)).toNat, (m (p+2*i+1)).toNat)

/-- Total on arbitrary memories. Only flag 1 enables the position reads.
The comparison count remains visible even when the output buffer is stale. -/
def readWords (m : Memory) : Bool × ℕ × List (ℕ × ℕ) :=
  let count := (m 214).toNat
  if m 215 = 1 then (true, count, readPairs m (m 213).toNat count)
  else (false, count, [])

theorem readPairs_eq {m : Memory} {p : ℕ} {xs : List (Fin u × Fin u)}
    (h : B.PairsAt m p xs) : readPairs m p xs.length = xs.map positions := by
  apply List.ext_getElem
  · simp [readPairs]
  · intro i hi hi'
    obtain ⟨a,b⟩ := h ⟨i, by simpa using hi'⟩
    simp only [readPairs, List.getElem_map, List.getElem_range, a, b, Int.toNat_natCast,
      positions, List.get_eq_getElem]

theorem readWords_eq {I : Input u n k} {m : Memory} (h : I.Answer m) :
    readWords m = (decide (I.K ≤ I.Q), I.K, I.result.map positions) := by
  obtain ⟨p,c,f,xs⟩ := h
  have len := I.result_length
  by_cases ok : I.K ≤ I.Q
  · rw [Input.emitted, ite_eq_left ok] at len
    simpa [readWords, p, c, f, ok, len] using
      congrArg (fun ps => (true, I.K, ps)) (readPairs_eq xs)
  · simp [readWords, c, f, ok, Input.result]

theorem readWords_reject {I : Input u n k} {m : Memory} (h : I.Answer m)
    (reject : I.Q < I.K) : readWords m = (false, I.K, []) := by
  simp [readWords_eq h, Input.result, Nat.not_le.mpr reject]

theorem readWords_accept {I : Input u n k} {m : Memory} (h : I.Answer m)
    (ok : I.K ≤ I.Q) : readWords m = (true, I.K, I.trace.map positions) := by
  simp [readWords_eq h, Input.result, ok]

theorem readWords_nodup {I : Input u n k} {m : Memory} (h : I.Answer m) :
    (readWords m).2.2.Nodup := by
  rw [readWords_eq h]
  exact I.result_spec.1.map positions_injective

theorem readWords_length {I : Input u n k} {m : Memory} (h : I.Answer m) :
    (readWords m).2.2.length = I.emitted := by
  simp only [readWords_eq h, List.length_map, I.result_length]

theorem readWords_mem {I : Input u n k} {m : Memory} (h : I.Answer m)
    (i j : Fin u) :
    (i.val, j.val) ∈ (readWords m).2.2 ↔ (i,j) ∈ I.result := by
  rw [readWords_eq h]
  change positions (i,j) ∈ I.result.map positions ↔ _
  exact List.mem_map_of_injective positions_injective

theorem readWords_range {I : Input u n k} {m : Memory} (h : I.Answer m)
    {p : ℕ × ℕ} (hp : p ∈ (readWords m).2.2) : p.1 < u ∧ p.2 < u := by
  rw [readWords_eq h] at hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨q.1.isLt,q.2.isLt⟩

theorem readWords_xor {I : Input u n k} {m : Memory} (h : I.Answer m)
    (i j : Fin u) :
    (i.val, j.val) ∈ (readWords m).2.2 ↔ I.K ≤ I.Q ∧ I.f i ^^^ I.f j = B.mask I.e :=
  (readWords_mem h i j).trans (I.result_spec.2.2 i j)

/-- A subsequent computation may freely reuse memory outside the three
header words and the emitted positions. In particular no buffer cells
are required on rejection. -/
theorem answer_frame {I : Input u n k} {m z : Memory} (h : I.Answer m)
    (head : ∀ a, 213 ≤ a → a ≤ 215 → z a = m a)
    (body : ∀ a, I.out ≤ a → a < I.out + 2*I.emitted → z a = m a) :
    I.Answer z := by
  obtain ⟨p,c,f,xs⟩ := h
  refine ⟨(head _ (by decide) (by decide)).trans p, (head _ (by decide) (by decide)).trans c,
    (head _ (by decide) (by decide)).trans f, fun i => ?_⟩
  have len := I.result_length
  exact ⟨(body _ (by omega) (by omega)).trans (xs i).1,
    (body _ (by omega) (by omega)).trans (xs i).2⟩

end Pilot.R.Check
