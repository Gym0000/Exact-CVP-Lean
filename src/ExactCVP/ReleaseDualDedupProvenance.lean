import ExactCVP.ReleaseDualDedupPlaced

/-! # Original occurrence ranks and resident coefficient lookups -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open DedupPayload (interpret group representatives)
variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h d : Coeff n}
  {g : Pair n → Fin m → ℤ} {ps : List (Pair n)}

variable {B : GroupSlice.Bases} {raw : List (Pair n)} {all : Pairs raw.length u}
  {j c b : ℕ} {P : Program} {t : State}

/-- The two ID *regions* are separate, including when the projected lengths
agree or a zero stride makes row bases coincide with ID bases. -/
theorem separate (F : ℕ) (X Y : IntTable r m) :
    Disjoint (rg (payload F r m) ((kept X).length*2))
      (rg (payload (advance F r m) r m) ((kept Y).length*2)) := by
  have := kept_le X
  apply apart_disjoint
  left
  simp only [advance, payload, rows, positions]
  omega

/-- The relative position preserved at each rank lifts to the greatest raw
occurrence in this digit group. There is no tie-breaking by ID value. -/
theorem original_last {T : IntTable (GroupSlice.positions raw d).length m}
    (o : Projection F c A (sliceIDs raw d all) g (selectPairs raw d) T v)
    (rep : GroupSlice.Represents raw A all) (j : Fin (keepRows g (selectPairs raw d)).length) :
    let is := GroupSlice.positions raw d
    let i := o.source j
    let t := is.get i
    let q := (keepRows g (selectPairs raw d)).get j
    v (positions F is.length+j.val) = (i.val : ℤ) ∧
    raw.get t = q ∧ TileRows.key (raw.get t) = d ∧
    v (payload F is.length m+j.val*2) = ((all t).1.val : ℤ) ∧
    v (payload F is.length m+j.val*2+1) = ((all t).2.val : ℤ) ∧
    (∀ e : Fin m, v (rows F is.length+j.val*m+e.val) = g q e) ∧
    ∀ a, TileRows.key (raw.get a) = d → g (raw.get a) = g q → a ≤ t := by
  obtain ⟨pos, left, right, eq, row, top⟩ := o.read j
  refine ⟨pos, (rep _).trans eq, GroupSlice.mem_positions.mp (List.get_mem _ _),
    left, right, row, ?_⟩
  intro a key same
  obtain ⟨b, rfl⟩ := List.mem_iff_get.mp (GroupSlice.mem_positions.mpr key)
  have strict : StrictMono (GroupSlice.positions raw d).get :=
    List.pairwise_iff_get.mp (GroupSlice.positions_strict ..)
  exact strict.monotone (top b ((congrArg g (rep _).symm).trans same))

/-- The sorted stream still contains the original occurrence number at the
relative position read from either output. Its base and descriptor are the
unchanged high data, independent of the borrowed low pointer registers. -/
theorem Extracted.original (o : Extracted W B F j raw d C A h all s z)
    {U : Window} (l : GroupSlice.Layout U B raw.length (TileRows.chosen raw).length m c)
    (endpt : GroupSlice.top B raw.length (TileRows.chosen raw).length m
      (GroupSlice.positions raw d).length ≤ F) :
    let is := GroupSlice.positions raw d
    let base := B.sorted + GroupSlice.offset B j s
    (∀ i : Fin is.length, z (base+i.val) = ((is.get i).val : ℤ)) ∧
    (∀ i : Fin (keepRows (C.midRow h) (selectPairs raw d)).length,
      z (base+(z (positions F is.length+i.val)).toNat) =
        ((is.get (o.result.mid.source i)).val : ℤ)) ∧
    (∀ i : Fin (keepRows C.diffRow (selectPairs raw d)).length,
      z (base+(z (positions (advance F is.length m) is.length+i.val)).toNat) =
        ((is.get (o.result.delta.source i)).val : ℤ)) := by
  intro is base
  obtain ⟨v, _, done, _, tr, _⟩ := o.breakpoint
  have saved := preserved (slice_layout l endpt).high tr.path.frame
  have source (i : Fin is.length) : z (base+i.val) = ((is.get i).val : ℤ) := by
    have hi := l.sorted.high
    have cap : B.sorted + raw.length ≤ F := by unfold GroupSlice.top at endpt; omega
    have len : GroupSlice.offset B j s + is.length ≤ raw.length := done.physical.slice.bound
    have := i.isLt
    exact (saved.prior _ (by unfold base; omega) (by unfold base; omega)).trans
      (done.physical.read i).1
  refine ⟨source, ?_, ?_⟩
  · intro i
    rw [(o.result.mid.read i).1, Int.toNat_natCast]
    exact source _
  · intro i
    rw [(o.result.delta.read i).1, Int.toNat_natCast]
    exact source _

/-- Interpreting a resident pair of IDs gives exactly the two signed coefficient
rows read by the recovery decoder. -/
theorem Projection.lookupAt (o : Projection F c A ids g ps X v) (coef : TableAt v x A)
    (i : Fin (keepRows g ps).length) :
    RecoverRows.PairAt v x u n (payload F r m + i.val*2) ((keepRows g ps).get i) := by
  have pair := o.idsAt i
  simp only [RecoverRows.PairAt, pair.1, pair.2, Int.toNat_natCast, ← o.lookup i]
  exact ⟨⟨by omega, by exact_mod_cast (ids (o.source i)).1.isLt⟩,
    ⟨by omega, by exact_mod_cast (ids (o.source i)).2.isLt⟩, coef _, coef _⟩

theorem Group.lookup (o : Group F C A h ids ps v)
    (before : Before F x (u*n)) (coef : TableAt s x A)
    (saved : Preserved F (mids C A h ids) (deltas C A ids) s v) :
    (∀ i : Fin (keepRows (C.midRow h) ps).length,
      RecoverRows.PairAt v x u n ((v 237).toNat+i.val*2) ((keepRows (C.midRow h) ps).get i)) ∧
    (∀ i : Fin (keepRows C.diffRow ps).length,
      RecoverRows.PairAt v x u n ((v 221).toNat+i.val*2) ((keepRows C.diffRow ps).get i)) := by
  have prior := before_table before saved.prior coef
  simp only [o.physical.w.ids, o.physical.z.ids, Int.toNat_natCast]
  exact ⟨o.mid.lookupAt prior, o.delta.lookupAt prior⟩

/-- Only the decoder's own descriptor and other input data remain to supply.
The two ID tables and their semantic agreement are obtained from this run. -/
theorem Group.ready (o : Group F C A h ids ps v) {ys : List (Coeff n)}
    (pos : 0 < ps.length) (hy : 0 < ys.length) {L : RecoverRows.Bases} {pad w : ℕ}
    (lay : RecoverRows.Layout L pad n (keepRows (C.midRow h) ps).length
      (keepRows C.diffRow ps).length ys.length u)
    (pm : L.mid = (v 237).toNat) (pd : L.diff = (v 221).toNat)
    (header : RecoverRows.Header L n v) (coef : TableAt v L.x A)
    (other : TableAt v L.other ys.get) (shift : Edge.RowAt v L.shift h)
    (wa : FitsTable w A) (wy : FitsTable w ys.get) (wh : Edge.Fits w h) :
    RecoverRows.Ready L pad w o.arrays (C.rectangle h ps ys (RecoverRows.keep_pos (C.midRow h) pos)
      (RecoverRows.keep_pos C.diffRow pos) hy) h v := by
  obtain ⟨_, _, mid, diff, rep, _⟩ := o.rectangle ys pos hy
  exact ⟨lay, ⟨wa, wy, wh⟩, rep, ⟨header, coef, pm.symm ▸ mid, pd.symm ▸ diff, other, shift⟩⟩

#print axioms separate
#print axioms original_last
#print axioms Extracted.original
#print axioms Projection.lookupAt
#print axioms Group.lookup
#print axioms Group.ready

end CVPRelease.DualDedup
