import ExactCVP.ReleaseGroupLoadSetup

/-! # Reusable physical evidence for the chosen schedule -/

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

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- Every descriptor addresses its entire chronological list of raw positions.
The offset is read from the actual first descriptor word. -/
def Routed (b : Bases) (m : ℕ) (raw : List (Pair n)) (s : Memory) : Prop :=
  let B := b.slice raw.length m
  ∀ j (hj : j < (chosen raw).length), GroupSlice.Slice B (chosen raw).length j
    (GroupSlice.offset B j s) (GroupSlice.positions raw (chosen raw)[j]) s

/-- The PC, low memory, workspace, and all arrays used only during construction
are absent from this predicate. In particular no group count register is read. -/
structure High (b : Bases) (raw : List (Pair n)) (C : Cleared m n) (A : IntTable u n)
    (h : Coeff n) (p : Pairs raw.length u) (s : Memory) : Prop where
  space : Space b raw.length (chosen raw).length m
  rep : GroupSlice.Represents raw A p
  tables : GroupSlice.Tables (b.slice raw.length m) (mids C A h p) (deltas C A p) (idTable p) s
  routed : Routed b m raw s

/-- Precisely the data needed to call the loader. A valid group number is
checked separately, so an empty build also supplies an entry state. -/
structure Entry (b : Bases) (j : ℕ) (raw : List (Pair n)) (C : Cleared m n)
    (A : IntTable u n) (h : Coeff n) (p : Pairs raw.length u) (s : Memory) : Prop where
  high : High b raw C A h p s
  bank : Bank b raw.length m j s

theorem of_handoff {tab : ℕ} {f : Fin raw.length → ℕ}
    (space : Space b raw.length (chosen raw).length m)
    (rep : GroupSlice.Represents raw A p)
    (hand : GroupOrder.Handoff b.sorted tab b.desc raw f s)
    (mid : TableAt s b.mid (mids C A h p)) (delta : TableAt s b.delta (deltas C A p))
    (pairs : IdsAt s b.pairs p) : High b raw C A h p s :=
  ⟨space, rep, ⟨mid, delta, DedupPayload.ids_table.mp pairs⟩,
    fun _ hj => GroupSlice.handoff_slice hand hj⟩

/-- Agreement on just the five source intervals suffices. -/
theorem High.transport (a : High b raw C A h p s)
    (fr : ∀ i ∈ GroupSlice.sources (b.slice raw.length m) raw.length (chosen raw).length m,
      v i = s i) : High b raw C A h p v := by
  let B := b.slice raw.length m
  have mid (i e) := fr _ (show _ ∈ GroupSlice.sources B raw.length (chosen raw).length m from
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Edge.row_mem B.mid i e)))))
  have delta (i e) := fr _ (show _ ∈ GroupSlice.sources B raw.length (chosen raw).length m from
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Edge.row_mem B.delta i e)))))
  have pairs (i e) := fr _ (show _ ∈ GroupSlice.sources B raw.length (chosen raw).length m from
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Edge.row_mem B.pairs i e))))
  refine ⟨a.space, a.rep, ⟨fun i e => (mid i e).trans (a.tables.mid i e),
    fun i e => (delta i e).trans (a.tables.delta i e),
    fun i e => (pairs i e).trans (a.tables.pairs i e)⟩, ?_⟩
  intro j hj
  have sl := a.routed j hj
  have desc (i : ℕ) (hi : i ∈ rg B.desc (2*(chosen raw).length)) :=
    fr _ (Finset.mem_union_right _ hi)
  have start := desc (B.desc+2*j) (mem_rg.mpr (by omega))
  have same : GroupSlice.offset B j v = GroupSlice.offset B j s := congrArg Int.toNat start
  rw [same]
  refine ⟨hj, sl.positive, sl.bound, start.trans sl.start,
    (desc (B.desc+2*j+1) (mem_rg.mpr (by omega))).trans sl.count, Radix.ids_iff.mp ?_⟩
  intro i hi
  dsimp only [B] at *
  have := sl.bound
  exact (fr _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (mem_rg.mpr (by omega))))).trans (Radix.ids_iff.mpr sl.stream i hi)

theorem Space.source (l : Space b r g m)
    (hi : i ∈ GroupSlice.sources (b.slice r m) r g m) : 256 < i ∧ i < b.F := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := l
  simp only [GroupSlice.sources, Bases.slice, Finset.mem_union, mem_rg] at hi
  omega

theorem High.keep (a : High b raw C A h p s)
    (fr : ∀ i, 256 < i → i < b.F → v i = s i) : High b raw C A h p v :=
  a.transport fun i hi => fr i (a.space.source hi).1 (a.space.source hi).2

/-- A caller can restore only the bank or update the index, even after
overwriting the whole of temporary storage and the old low ports. -/
theorem High.reenter (a : High b raw C A h p s)
    (fr : ∀ i, 256 < i → i < b.F → v i = s i)
    (bank : Bank b raw.length m j v) : Entry b j raw C A h p v :=
  ⟨a.keep fr, bank⟩

theorem Entry.changeIndex (a : Entry b j raw C A h p s)
    (fr : ∀ i, 256 < i → i < b.F → v i = s i)
    (low : ∀ i, 165 ≤ i → i ≤ 173 → i ≠ 172 → v i = s i)
    (next : v 172 = (k : ℤ)) : Entry b k raw C A h p v := by
  refine a.high.reenter fr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, next, ?_⟩ <;>
    rw [low _ (by decide) (by decide) (by decide)]
  exacts [a.bank.dim, a.bank.count, a.bank.sorted, a.bank.desc, a.bank.pairs, a.bank.mid,
    a.bank.delta, a.bank.free]

#print axioms of_handoff
#print axioms High.transport
#print axioms High.keep
#print axioms Entry.changeIndex

end CVPRelease.GroupLoad
