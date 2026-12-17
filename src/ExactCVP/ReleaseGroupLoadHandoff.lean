import ExactCVP.ReleaseGroupLoadCost

/-! # Physical projections and provenance in the original occurrence stream -/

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

open DualDedup (positions rows payload)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- A projection has its own chronological map into the unfiltered raw list.
At each rank the position word indexes the resident sorted stream. The
published payload contains the two coefficient IDs at that exact occurrence. -/
structure Side (b : Bases) (j base count row ids pos : ℕ)
    (raw : List (Pair n)) (d : Coeff n) (p : Pairs raw.length u)
    (f : Pair n → Fin m → ℤ) (z : Memory) : Prop where
  size : z count = ((keepRows f (selectPairs raw d)).length : ℤ)
  rowPtr : z row = (rows base (selectPairs raw d).length : ℤ)
  idPtr : z ids = (payload base (selectPairs raw d).length m : ℤ)
  posPtr : z pos = (positions base (selectPairs raw d).length : ℤ)
  data : TableAt z (z row).toNat (f ∘ (keepRows f (selectPairs raw d)).get)
  last :
    let qs := keepRows f (selectPairs raw d)
    ∃ source : Fin qs.length → Fin raw.length, StrictMono source ∧
      IdsAt z (z ids).toNat (p ∘ source) ∧
      ∀ i, let t := source i
           let a := (z (b.desc+2*j)).toNat
           let l := (z ((z pos).toNat+i.val)).toNat
           l < (selectPairs raw d).length ∧
           z (b.sorted+a+l) = (t.val : ℤ) ∧
           raw.get t = qs.get i ∧ TileRows.key (raw.get t) = d ∧
           z ((z ids).toNat+i.val*2) = ((p t).1.val : ℤ) ∧
           z ((z ids).toNat+i.val*2+1) = ((p t).2.val : ℤ) ∧
           ∀ e, TileRows.key (raw.get e) = d → f (raw.get e) = f (qs.get i) → e ≤ t

theorem side_of_projection {base c row ids pos : ℕ} {f : Pair n → Fin m → ℤ}
    {X : IntTable (GroupSlice.positions raw d).length m}
    (rep : GroupSlice.Represents raw A p)
    (sl : GroupSlice.Slice (b.slice raw.length m) (chosen raw).length j
      (GroupSlice.offset (b.slice raw.length m) j z) (GroupSlice.positions raw d) z)
    (o : DualDedup.Projection base c A (sliceIDs raw d p) f (selectPairs raw d) X z)
    (ptr : DualDedup.Pointers c row ids pos base (GroupSlice.positions raw d).length m
      (DualDedup.kept X).length z) : Side b j base c row ids pos raw d p f z := by
  have strict : StrictMono (GroupSlice.positions raw d).get :=
    List.pairwise_iff_get.mp (GroupSlice.positions_strict ..)
  refine ⟨o.count, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← GroupSlice.positions_length]
    exact ptr.dest
  · rw [← GroupSlice.positions_length]
    exact ptr.ids
  · rw [← GroupSlice.positions_length]
    exact ptr.pos
  · rw [ptr.dest, Int.toNat_natCast]
    exact o.data
  · refine ⟨(GroupSlice.positions raw d).get ∘ o.source, strict.comp o.stable, ?_, ?_⟩
    · rw [ptr.ids, Int.toNat_natCast]
      exact o.idsAt
    intro i
    obtain ⟨index, eq, key, left, right, _, top⟩ := DualDedup.original_last o rep i
    simp only [ptr.pos, ptr.ids, Int.toNat_natCast, index]
    exact ⟨(o.source i).isLt.trans_eq (GroupSlice.positions_length ..),
      Radix.ids_iff.mpr sl.stream _ (o.source i).isLt, eq, key, left, right, top⟩

/-- All published pointers and counts refer to this memory and this key.
The two sides are allowed to have different sizes and different source IDs. -/
structure Handoff (b : Bases) (j : ℕ) (raw : List (Pair n)) (d : Coeff n)
    (C : Cleared m n) (h : Coeff n) (p : Pairs raw.length u) (z : Memory) : Prop where
  key : ∃ hj : j < (chosen raw).length, (chosen raw)[j] = d
  positive : 0 < (selectPairs raw d).length
  count : z 211 = ((selectPairs raw d).length : ℤ)
  dim : z 212 = (m : ℤ)
  next : z 234 = (b.next raw.length (selectPairs raw d).length m : ℤ)
  mid : Side b j (b.work raw.length m) 235 236 237 238 raw d p (C.midRow h) z
  delta : Side b j (advance (b.work raw.length m) (selectPairs raw d).length m)
    22 217 221 216 raw d p C.diffRow z

theorem Visit.handoff (o : Visit W b j raw d C A h p s z k) :
    Handoff b j raw d C h p z := by
  obtain ⟨hj, rfl⟩ := o.key
  have e := o.entry.high
  have sl := e.routed j hj
  have phys := o.group.physical
  refine ⟨o.key, o.positive, ?_, phys.dim, ?_,
    side_of_projection e.rep sl o.group.mid phys.w, ?_⟩
  · rw [← GroupSlice.positions_length]
    exact phys.count
  · rw [← GroupSlice.positions_length]
    exact phys.next
  · rw [← GroupSlice.positions_length]
    exact side_of_projection e.rep sl o.group.delta phys.z

theorem Visit.frontier (o : Visit W b j raw d C A h p s z k) :
    let l := (selectPairs raw d).length
    z 234 = ((b.F + 2*(raw.length*m) + 2*raw.length + 10*l + 2*(l*m) : ℕ) : ℤ) ∧
    ∀ i, (z 234).toNat ≤ i → z i = s i := by
  rw [o.handoff.next, Int.toNat_natCast]
  exact ⟨congrArg Nat.cast (next_eq ..), by rw [← GroupSlice.positions_length]; exact o.saved.future⟩

/-- Signed projected rows and independent coefficient maps for the decoder. -/
theorem Visit.rectangle (o : Visit W b j raw d C A h p s z k)
    (ys : List (Coeff n)) (hy : 0 < ys.length) :
    let ps := selectPairs raw d
    let R := C.rectangle h ps ys (RecoverRows.keep_pos (C.midRow h) o.positive)
      (RecoverRows.keep_pos C.diffRow o.positive) hy
    let D := o.group.arrays
    R.Compatible ∧ TableAt z (z 236).toNat (R.wRows C h) ∧ TableAt z (z 217).toNat (R.zRows C) ∧
    RecoverRows.IDs z (z 237).toNat D.mid ∧ RecoverRows.IDs z (z 221).toNat D.diff ∧
    RecoverRows.Represents D R ∧ z 235 = ((keepRows (C.midRow h) ps).length : ℤ) ∧
    z 22 = ((keepRows C.diffRow ps).length : ℤ) :=
  ⟨C.rectangle_compatible h (d := d) (fun _ hm => (Twice.mem_selectPairs.mp hm).2)
    _ _ _, o.group.rectangle ys o.positive hy⟩

#print axioms side_of_projection
#print axioms Visit.handoff
#print axioms Visit.frontier
#print axioms Visit.rectangle

end CVPRelease.GroupLoad
