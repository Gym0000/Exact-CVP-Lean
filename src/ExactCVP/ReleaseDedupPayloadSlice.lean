import ExactCVP.ReleaseDedupPayloadAutoPlaced

/-! # Last representatives in a stable slice of the original occurrence list -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Twice (Pair keepRows Cleared)

variable {u n : ℕ} {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h : Fin n → ℤ}
  {g : Pair n → Fin m → ℤ}

variable {raw : List (Pair n)} {f : Fin raw.length → ℕ} {all : Pairs raw.length u}
  {i : Fin raw.length}

/-- The order on a physical key slice is inherited from the original input.
It is independent of the numerical order of the two words at each position. -/
theorem slice_order {N : ℕ} (key : Fin N → ℕ) (c : ℕ) :
    StrictMono (Pilot.B.ids key c).get :=
  List.pairwise_iff_get.mp ((List.pairwise_lt_finRange N).filter (fun j => key j == c))

theorem slice_complete {N : ℕ} {key : Fin N → ℕ} {c : ℕ} {j : Fin N} (hit : key j = c) :
    ∃ b, (Pilot.B.ids key c).get b = j :=
  List.mem_iff_get.mp (by simp [Pilot.B.ids, hit])

/-- The locally returned position lifts to the greatest matching original
occurrence with this label. The raw source pair is read there, even when
several positions interpret as the same coefficient pair. -/
theorem GroupResult.original_last {X : IntTable (Pilot.B.ids f (f i)).length m}
    (res : GroupResult s B src dst w A (all ∘ (Pilot.B.ids f (f i)).get) g X z)
    (rep : ∀ j, interpret A (all j) = raw.get j)
    (same : ∀ a b, f a = f b ↔ TileRows.key (raw.get a) = TileRows.key (raw.get b)) :
    let ps := Twice.selectPairs raw (TileRows.key (raw.get i))
    let kept := keepRows g ps
    ∀ j : Fin kept.length, ∃ a : Fin (Pilot.B.ids f (f i)).length,
      let original := (Pilot.B.ids f (f i)).get a
      z (B.ids+j.val) = (a.val : ℤ) ∧
      raw.get original = kept.get j ∧ f original = f i ∧
      z (dst+j.val*2) = ((all original).1.val : ℤ) ∧
      z (dst+j.val*2+1) = ((all original).2.val : ℤ) ∧
      (∀ c : Fin m, z (B.dest+j.val*m+c.val) = g (kept.get j) c) ∧
      ∀ b, f b = f i → g (raw.get b) = g (kept.get j) → b ≤ original := by
  dsimp only
  rw [← group_key_slice all rep same i]
  intro j
  obtain ⟨a, pos, value, left, right, row, top⟩ := res.read j
  let original := (Pilot.B.ids f (f i)).get a
  have member : original ∈ Pilot.B.ids f (f i) := List.get_mem _ a
  have label : f original = f i := beq_iff_eq.mp (List.mem_filter.mp member).2
  refine ⟨a, pos, (rep original).symm.trans value, label, left, right, row, ?_⟩
  intro b hb equal
  obtain ⟨p, rfl⟩ := slice_complete hb
  exact (slice_order f (f i)).monotone (top p ((congrArg g (rep _)).trans equal))

/-- Interpret gathered rows and two-word IDs at local offsets in an
ordered slice. The projection g can be either C.midRow h or C.diffRow.
The caller supplies no retained positions or output values. -/
theorem slice_run (g : Pair n → Fin m → ℤ) (i : Fin raw.length)
    (rep : ∀ j, interpret A (all j) = raw.get j)
    (same : ∀ a b, f a = f b ↔ TileRows.key (raw.get a) = TileRows.key (raw.get b))
    (lay : Layout W B src dst (Pilot.B.ids f (f i)).length m)
    (args : AutoArgs s B src dst (Pilot.B.ids f (f i)).length m)
    (rows : TableAt s B.source (g ∘ raw.get ∘ (Pilot.B.ids f (f i)).get))
    (pairs : IdsAt s src (all ∘ (Pilot.B.ids f (f i)).get))
    (hw : DistinctRows.width (Pilot.B.ids f (f i)).length m
      (dataWidth (g ∘ raw.get ∘ (Pilot.B.ids f (f i)).get)) ≤ W.width)
    (hu : u.size ≤ (W.env 0).width) :
    let indices := Pilot.B.ids f (f i)
    let X := g ∘ raw.get ∘ indices.get
    let w := dataWidth X
    let kept := keepRows g (Twice.selectPairs raw (TileRows.key (raw.get i)))
    Runs W autoDedup s (autoTicksFor indices.length m w kept.length)
      (autoWrites B dst indices.length m kept.length) (fun z =>
        GroupResult s B src dst w A (all ∘ indices.get) g X z ∧
        (chosen w X).map (raw.get ∘ indices.get) = kept ∧
        Materialized z B.dest (kept.map g) ∧
        IdsAt z dst (keepRows (g ∘ interpret A) (indices.map all)).get) := by
  let indices := Pilot.B.ids f (f i)
  let T := g ∘ raw.get ∘ indices.get
  have eq : ∀ j, T j = g (interpret A ((all ∘ indices.get) j)) :=
    fun j => congrArg g (rep (indices.get j)).symm
  have order := payload_ofFn (raw.get ∘ indices.get) g (dataWidth_fits T) (fun _ => rfl)
  rw [← List.map_ofFn, List.ofFn_get, KeyOrder.group same i] at order
  have len := congrArg List.length order
  rw [List.length_map] at len
  dsimp only
  rw [← len]
  apply (auto_group_run lay args rows pairs eq hw hu).result
  intro z _ h
  have mat := h.rows
  rw [group_key_slice all rep same i] at mat
  have out := h.payload
  unfold representatives at out
  rw [← List.map_ofFn, List.ofFn_get] at out
  exact ⟨h, order, mat, out⟩

#print axioms slice_complete
#print axioms slice_order
#print axioms GroupResult.original_last
#print axioms slice_run

end CVPRelease.DedupPayload
