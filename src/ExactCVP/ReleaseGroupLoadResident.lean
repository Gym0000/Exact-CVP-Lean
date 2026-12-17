import ExactCVP.ReleaseGroupLoadWords

/-! # Reentry with the exact flat arrays and build-time widths -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

open GroupSlice (records packed)
open LabelMaterial (InRange readIds)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {ids : Pairs r u} {w : ℕ}

theorem before_words {xs : List ℤ} (before : Before b.F a xs.length)
    (fr : ∀ i, 256 < i → i < b.F → z i = s i) (words : WordsAt s a xs) :
    WordsAt z a xs := by
  intro i
  have := i.isLt
  have := before.high
  have := before.bound
  exact (fr _ (by omega) (by omega)).trans (words i)

theorem Arrays.keep (a : Arrays b C A h ids s)
    (fr : ∀ i, 256 < i → i < b.F → z i = s i) : Arrays b C A h ids z := by
  have l := a.space
  refine ⟨l, DualDedup.before_table l.mid fr a.mid, DualDedup.before_table l.delta fr a.delta,
    DedupPayload.ids_table.mpr (DualDedup.before_table l.pairs fr
      (DedupPayload.ids_table.mp a.pairs)), before_words ?_ fr a.sorted, before_words ?_ fr a.desc⟩
  · rw [Radix.encode, List.length_map, (Radix.passes_perm ..).length_eq, List.length_finRange]
    exact l.sorted
  · rw [GroupOrder.encodePairs_length, GroupOrder.descriptors, List.length_map,
      ← GroupBuild.groups_eq]
    exact l.desc

/-- Read the semantic pairs from the actual source ID words. The coefficient
table interprets them. No raw list, key function or group order is a port. -/
theorem from_memory (bank : Bank b r m j t.mem) (valid : InRange t.mem b.pairs r u)
    (space : Space b r (GroupBuild.groups A (readIds t.mem b.pairs r u valid)) m)
    (mid : TableAt t.mem b.mid (mids C A h (readIds t.mem b.pairs r u valid)))
    (delta : TableAt t.mem b.delta (deltas C A (readIds t.mem b.pairs r u valid)))
    (sorted : WordsAt t.mem b.sorted (Radix.encode
      (Radix.passes (packed A (readIds t.mem b.pairs r u valid)) (List.finRange r) n)))
    (desc : WordsAt t.mem b.desc (GroupOrder.encodePairs
      (GroupOrder.descriptors (packed A (readIds t.mem b.pairs r u valid)))))
    (hj : j < GroupBuild.groups A (readIds t.mem b.pairs r u valid))
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let ids := readIds t.mem b.pairs r u valid
    let raw := records A ids
    ∃ q k, Returned b j raw ((chosen raw)[j]'hj) C A h (reindex A ids) P t q k ∧
      Arrays b C A h ids q.mem ∧
      ∀ i ≤ k, ∀ y ∈ (run P i t).support, Arrays b C A h ids y.mem := by
  have a : Arrays b C A h (readIds t.mem b.pairs r u valid) t.mem :=
    ⟨space, mid, delta, LabelMaterial.readIds_at valid, sorted, desc⟩
  obtain ⟨q, k, ret⟩ := from_arrays a bank hj live code
  exact ⟨q, k, ret, a.keep ret.visit.saved.prior,
    fun i hi y hy => a.keep (ret.saved i hi y hy).1.prior⟩

theorem width_le (bd : LabelMaterial.Bounds w C A h) (ids : Pairs r u) :
    sourceWidth C A h ids ≤ u.size + 2*(w+2) + n + 1 := by
  have cap : GroupSlice.width u n w ≤ u.size + 2*(w+2) + n + 1 := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [GroupSlice.width_eq, MatVec.sumWidth]
    omega
  have fit := GroupSlice.material_fits (p := ids) bd cap
  exact max_le (max_le (DedupPayload.dataWidth_le_iff.mpr fit.mid)
    (DedupPayload.dataWidth_le_iff.mpr fit.delta)) (DedupPayload.dataWidth_le_iff.mpr fit.pairs)

theorem polynomial_mono {v : ℕ} (le : w ≤ v) :
    polynomial m w a ≤ polynomial m v a := by
  have := Nat.mul_le_mul_right m le
  have := Nat.mul_le_mul_right m (show w+w+2 ≤ v+v+2 by omega)
  unfold polynomial price rate
  exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _) (by omega)

/-- Optional bound with the same signed width used before materialization.
The only sizes of lists in the rate are bit lengths. -/
theorem Returned.input_cost (o : Returned b j raw d C A h p P t q k)
    (bd : LabelMaterial.Bounds w C A h) {L : ℕ} (le : t.pc ≤ L) :
    q.time ≤ t.time + ((selectPairs raw d).length+1) *
      polynomial m (u.size + 2*(w+2) + n + 1) (addressBits (max b.F L)) :=
  (o.cost le).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (polynomial_mono (width_le bd p))) _)

#print axioms Arrays.keep
#print axioms from_memory
#print axioms width_le
#print axioms polynomial_mono
#print axioms Returned.input_cost

end CVPRelease.GroupLoad
