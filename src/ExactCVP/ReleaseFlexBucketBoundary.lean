import ExactCVP.ReleaseFlexBucketBounds

/-! # Width zero, quota zero, and runs starting with arbitrary stale data -/

namespace CVPRelease.FlexBucket

open CVP.Recombination (Draw)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot

variable {n k p Q : ℕ} {m : Memory}

/-- The empty key makes one bucket, including the diagonal. -/
theorem zero_width (φ : Draw 0 n) (xs : List (Coeff n)) :
    (request p Q φ xs).K = xs.length * xs.length ∧
    (request p Q φ xs).trace = (List.finRange xs.length) ×ˢ (List.finRange xs.length) ∧
    payload Q φ xs = if xs.length * xs.length ≤ Q then xs ×ˢ xs else [] := by
  have product : TileRows.hashPairs φ xs = xs ×ˢ xs := rfl
  rw [K_eq_length, trace_eq_stable, payload, product, List.length_product]
  exact ⟨rfl,rfl,rfl⟩

/-- At quota zero, empty success and rejection have different flags and
both require zero payload words. -/
theorem zero_quota {φ : Draw k n} {xs : List (Coeff n)} (d : Result p 0 φ xs m) :
    m 215 = (if TileRows.hashPairs φ xs = [] then 1 else 0) ∧
    overflow m = decide (TileRows.hashPairs φ xs ≠ []) ∧ emitted 0 φ xs = 0 ∧
    R.Check.readPayload xs.get m = [] := by
  rw [d.flag, d.exceeded, d.values]
  cases TileRows.hashPairs φ xs with
  | nil => simp_all [emitted, payload]
  | cons a l => simp_all [emitted, payload]

namespace Test

def noDigits : Draw 0 0 := (0,0)
def singleton : List (Coeff 0) := [0]

/-- At rank and key width zero the three arrays are empty. Only the
descriptor is installed in this test, leaving every higher cell untouched. -/
noncomputable def entry (Q : ℕ) (s : Memory) : Memory :=
  let a := (((s.update 201 0).update 202 1).update 203 0).update 204 1
  let b := (((a.update 205 Q).update 206 258).update 207 258).update 208 258
  let c := (((b.update 209 258).update 210 259).update 211 260).update 212 263
  c.update 213 267

theorem entry_loaded (Q : ℕ) (s : Memory) :
    (request 258 Q noDigits singleton).Loaded (entry Q s) := by
  rw [loaded_iff]
  refine ⟨?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  norm_num [B.desc, entry, singleton, Finsupp.update_apply]

theorem entry_high (Q : ℕ) (s : Memory) (a : ℕ) (ha : 256 < a) : entry Q s a = s a := by
  have step (x : Memory) (r : ℕ) (z : ℤ) (lo : r ≤ 256) : x.update r z a = x a := by
    simp [Finsupp.update_apply, show a ≠ r by omega]
  simp (disch := decide) only [entry, step]

theorem single_run (Q : ℕ) (s : Memory) :
    ∃ b v, Paid 258 Q noDigits singleton (program 0) (init (entry Q s)) v b :=
  paid (by decide) (by decide) (by decide) (entry_loaded Q s) rfl (At.self _)

/-- A rejected pair leaves the stale output untouched. The full count is one. -/
theorem rejected (s : Memory) :
    ∃ b v, Paid 258 0 noDigits singleton (program 0) (init (entry 0 s)) v b ∧
      R.Check.readWords v.mem = (false,1,[]) ∧ ∀ a, 266 ≤ a → v.mem a = s a := by
  obtain ⟨b,v,ret⟩ := single_run 0 s
  refine ⟨b,v,ret,(ret.result.reject (by decide)).2.2.1, ?_⟩
  intro a ha
  have hi : 256 < a := by omega
  have endAt : (request 258 0 noDigits singleton).out + 2*emitted 0 noDigits singleton = 267 := by
    decide
  exact (ret.final.high a hi (by
    have gap : (request 258 0 noDigits singleton).out-1 = 266 := by decide
    omega)).trans (entry_high 0 s a hi)

/-- At equality the two ID words overwrite arbitrary prior values. -/
theorem accepted (s : Memory) :
    ∃ b v, Paid 258 1 noDigits singleton (program 0) (init (entry 1 s)) v b ∧
      R.Check.readWords v.mem = (true,1,[(0,0)]) ∧ v.mem 267 = 0 ∧ v.mem 268 = 0 ∧
      v.mem 266 = s 266 ∧ v.mem 269 = s 269 := by
  obtain ⟨b,v,ret⟩ := single_run 1 s
  have yes := ret.result.equality (by decide)
  have pair := ret.result.pairs ⟨0, by decide⟩
  refine ⟨b,v,ret,yes.2.2.2.1,pair.1,pair.2,?_,?_⟩
  · exact (ret.final.high 266 (by decide) (.inr (.inl rfl))).trans (entry_high 1 s 266 (by decide))
  · exact (ret.final.high 269 (by decide) (.inr (.inr (by decide)))).trans
      (entry_high 1 s 269 (by decide))

end Test

#print axioms zero_width
#print axioms zero_quota
#print axioms Test.entry_loaded
#print axioms Test.rejected
#print axioms Test.accepted

end CVPRelease.FlexBucket
