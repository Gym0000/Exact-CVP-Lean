import ExactCVP.ReleaseGroupLoadBuild

/-! # Entry from the two flat word arrays of GroupOrder -/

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
open GroupOrder (encodePairs descriptors PairAt)
open StableLast (lastIDs)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- Invert the producer's flattened descriptor encoding. -/
theorem descriptor_at {ds : List (ℕ × ℕ)} (words : WordsAt s a (encodePairs ds))
    (hj : j < ds.length) : PairAt s (a+2*j) ds[j] := by
  induction ds generalizing a j with
  | nil => simp at hj
  | cons x xs ih =>
    change WordsAt s a ((x.1 : ℤ) :: (x.2 : ℤ) :: encodePairs xs) at words
    rw [wordsAt_cons, wordsAt_cons] at words
    cases j with
    | zero => exact ⟨words.1, words.2.1⟩
    | succ j =>
      rw [show a+2*(j+1) = a+1+1+2*j by omega]
      exact ih words.2.2 (by simpa using hj)

/-- Recover a contiguous stable slice using only the high ID array. -/
theorem sorted_slice {f : Fin r → ℕ} (bound : ∀ i, f i < 2^n)
    (words : WordsAt s a (Radix.encode (Radix.passes f (List.finRange r) n))) (i : Fin r) :
    WordsAt s (a+Slots.home f i) (Radix.encode (Pilot.B.ids f (f i))) := by
  let xs := Radix.passes f (List.finRange r) n
  have ord : Slots.Ordered f xs :=
    ⟨Radix.passes_perm .., Radix.passes_sorted bound _⟩
  have eq : (xs.drop (Slots.home f i)).take (Slots.multiplicity f (f i)) =
      Pilot.B.ids f (f i) := (ord.slice (f i)).trans (Radix.passes_stable ..)
  rw [← eq]
  apply Radix.ids_iff.mp
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have lt : Slots.home f i+j < xs.length := by omega
  rw [Nat.add_assoc, Radix.ids_iff.mpr words _ lt, List.getElem_take, List.getElem_drop]

theorem routed_of_words {f : Fin raw.length → ℕ} {w : ℕ}
    (bound : ∀ i, f i < 2^w)
    (same : ∀ i j, f i = f j ↔ TileRows.key (raw.get i) = TileRows.key (raw.get j))
    (sorted : WordsAt s b.sorted (Radix.encode (Radix.passes f (List.finRange raw.length) w)))
    (desc : WordsAt s b.desc (encodePairs (descriptors f))) : Routed b m raw s := by
  intro j hj
  have keys := KeyOrder.keys same
  have lt : j < (lastIDs f).length := by rw [← keys, List.length_map] at hj; exact hj
  let i := (lastIDs f)[j]
  have key : TileRows.key (raw.get i) = (chosen raw)[j] := by
    have e := List.getElem_of_eq keys (by simpa using lt)
    rw [List.getElem_map] at e
    exact e
  have ptr := descriptor_at desc (j := j) (by simpa [descriptors] using lt)
  simp only [descriptors, List.getElem_map] at ptr
  have start : s (b.desc+2*j) = (Slots.home f i : ℤ) := ptr.1
  have off : GroupSlice.offset (b.slice raw.length m) j s = Slots.home f i := by
    rw [GroupSlice.offset, Bases.slice, start, Int.toNat_natCast]
  have eq : Pilot.B.ids f (f i) = GroupSlice.positions raw (chosen raw)[j] := by
    apply GroupSlice.positions_unique ((List.pairwise_lt_finRange _).filter _)
    exact (KeyOrder.group same i).trans (congrArg (selectPairs raw) key)
  rw [off, ← eq]
  exact ⟨hj, Slots.multiplicity_pos f i, Slots.home_bound f i, start, ptr.2,
    sorted_slice bound sorted i⟩

/-- The two word lists here are exactly the two high conclusions of
GroupBuild.Built.words. The old count, home, stop and label arrays
are unnecessary. -/
structure Arrays (b : Bases) (C : Cleared m n) (A : IntTable u n) (h : Coeff n)
    (ids : Pairs r u) (s : Memory) : Prop where
  space : Space b r (GroupBuild.groups A ids) m
  mid : TableAt s b.mid (mids C A h ids)
  delta : TableAt s b.delta (deltas C A ids)
  pairs : IdsAt s b.pairs ids
  sorted : WordsAt s b.sorted (Radix.encode (Radix.passes (packed A ids) (List.finRange r) n))
  desc : WordsAt s b.desc (encodePairs (descriptors (packed A ids)))

variable {ids : Pairs r u}

theorem Arrays.of_built {l : GroupBuild.Plan} {y : ℕ} {Y : IntTable y n}
    (built : GroupBuild.Built l C A Y h ids s)
    (space : Space (ofPlan l) r (GroupBuild.groups A ids) m) :
    Arrays (ofPlan l) C A h ids s :=
  ⟨space, built.material.mid, built.material.delta, built.material.material.input.pairs,
    built.words.2.1, built.words.2.2⟩

theorem Arrays.high_for (a : Arrays b C A h ids s)
    (eq : records A ids = raw) (len : raw.length = r) :
    High b raw C A h (ids ∘ Fin.cast len) s := by
  subst r
  have rep := GroupSlice.represents_iff.mpr eq
  have space := a.space
  rw [GroupBuild.groups, eq] at space
  exact ⟨space, rep, ⟨a.mid, a.delta, DedupPayload.ids_table.mp a.pairs⟩,
    routed_of_words (GroupSlice.packed_lt A ids) (GroupSlice.packed_same rep) a.sorted a.desc⟩

theorem Arrays.high (a : Arrays b C A h ids s) :
    High b (records A ids) C A h (reindex A ids) s :=
  a.high_for rfl (GroupSlice.records_length ..)

theorem Arrays.entry (a : Arrays b C A h ids s) (bank : Bank b r m j s) :
    Entry b j (records A ids) C A h (reindex A ids) s :=
  ⟨a.high, by rw [GroupSlice.records_length]; exact bank⟩

theorem from_arrays (a : Arrays b C A h ids t.mem) (bank : Bank b r m j t.mem)
    (hj : j < GroupBuild.groups A ids) (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let raw := records A ids
    ∃ q k, Returned b j raw ((chosen raw)[j]'hj) C A h (reindex A ids) P t q k :=
  placed (a.entry bank) hj live code

#print axioms descriptor_at
#print axioms sorted_slice
#print axioms routed_of_words
#print axioms Arrays.of_built
#print axioms Arrays.high
#print axioms from_arrays

end CVPRelease.GroupLoad
