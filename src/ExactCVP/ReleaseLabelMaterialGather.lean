import ExactCVP.ReleaseLabelMaterialLayout

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}

/-- Install both source pointers and both destination pointers. -/
def selectText : Text :=
  .seq (block idOps)
    (.seq (block (locate ⟨234, by decide⟩ ⟨222, by decide⟩ ⟨234, by decide⟩ ⟨211, by decide⟩))
    (.seq (block (locate ⟨235, by decide⟩ ⟨222, by decide⟩ ⟨235, by decide⟩ ⟨211, by decide⟩))
    (.seq (block (locate ⟨236, by decide⟩ ⟨225, by decide⟩ ⟨233, by decide⟩ ⟨211, by decide⟩))
          (block (locate ⟨237, by decide⟩ ⟨226, by decide⟩ ⟨233, by decide⟩ ⟨211, by decide⟩)))))

def gatherBody : Text :=
  .seq selectText (.seq rowText (block (put ⟨239, by decide⟩ ⟨227, by decide⟩ ⟨233, by decide⟩)))

def gatherText := scan gatherBody
def gatherTicks (r n : ℕ) := scanTicks r (13+(rowTicks n+2))

theorem gather_clean : coinFree (lowered gatherText) = true := rfl
theorem gather_size : (lowered gatherText).size = 49 := rfl
theorem gather_rate (r n : ℕ) : gatherTicks r n = 5+r*(21*n+25) := by
  unfold gatherTicks scanTicks rowTicks
  ring

theorem ptr_sub (b : Bases) (r n : ℕ) : pointers ⊆ gatherWrites b r n :=
  (show pointers ⊆ gatherTemps from Finset.subset_union_left).trans
    (Finset.subset_union_right.trans Finset.subset_union_left)

theorem select_exact (l : GatherLayout W b u r n) (d : Input b A h ids s) (i : Fin r)
    (one : s 231 = 1) (index : s 233 = (i.val : ℤ)) (hu : u.size ≤ (W.env 0).width) :
    ∃ z, ExactRun W selectText s z 13 pointers ∧
      Ready (b.rows+(ids i).1.val*n) (b.rows+(ids i).2.val*n) b.shift
        (b.plus+i.val*n) (b.minus+i.val*n) (A (ids i).1) (A (ids i).2) h z := by
  have wn := l.shift.len
  have wr : r.size ≤ (W.env 0).width := address_word l.label.len
  obtain ⟨t, read, fst, snd⟩ := ids_exact i l.pairs hu one index d.args.pairs d.pairs
  have start := read.enlarge (show {234,235} ⊆ pointers by decide)
  have dt := d.keep l (start.frame.mono (ptr_sub ..))
  obtain ⟨v, left, pl⟩ := locate_exact 234 222 234 211 (by decide) (ids i).1 l.rows wn hu
    dt.args.rows fst dt.args.cols
  obtain ⟨e, right, pr⟩ := locate_exact 235 222 235 211 (by decide) (ids i).2 l.rows wn hu
    ((left.frame 222 (by decide)).trans dt.args.rows) ((left.frame 235 (by decide)).trans snd)
    ((left.frame 211 (by decide)).trans dt.args.cols)
  have pre := start.seq ((left.enlarge (by decide)).seq (right.enlarge (by decide)))
  have de := d.keep l (pre.frame.mono (ptr_sub ..))
  have ie := (pre.frame 233 (by decide)).trans index
  obtain ⟨f, plus, pp⟩ := locate_exact 236 225 233 211 (by decide) i l.dest.left wn wr
    de.args.plus ie de.args.cols
  obtain ⟨z, minus, pm⟩ := locate_exact 237 226 233 211 (by decide) i l.dest.right wn wr
    ((plus.frame 226 (by decide)).trans de.args.minus) ((plus.frame 233 (by decide)).trans ie)
    ((plus.frame 211 (by decide)).trans de.args.cols)
  have path := start.seq ((left.enlarge (by decide)).seq ((right.enlarge (by decide)).seq
    ((plus.enlarge (by decide)).seq (minus.enlarge (by decide)))))
  have dz := d.keep l (path.frame.mono (ptr_sub ..))
  have last := (plus.enlarge (show _ ⊆ ({236,237} : Finset ℕ) by decide)).seq
    (minus.enlarge (by decide))
  exact ⟨z, path, (path.frame 231 (by decide)).trans one,
    (last.frame 234 (by decide)).trans ((right.frame 234 (by decide)).trans pl),
    (last.frame 235 (by decide)).trans pr, dz.args.shift, (minus.frame 236 (by decide)).trans pp,
    pm, dz.rows _, dz.rows _, dz.shift⟩

structure GatheredAt (b : Bases) (A : IntTable u n) (h : Fin n → ℤ) (ids : Pairs r u)
    (i : Fin r) (s : Memory) : Prop where
  plus : RowAt s (b.plus+i.val*n) (sums A h ids i)
  minus : RowAt s (b.minus+i.val*n) (diffs A ids i)
  key : s (b.label+i.val) = keys A ids i

theorem GatheredAt.keep {i : Fin r} (d : GatheredAt b A h ids i s)
    (eq : On (slice b n i) s z) : GatheredAt b A h ids i z :=
  ⟨fun j => (eq _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (slot_mem _ j)))).trans (d.plus j),
   fun j => (eq _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (slot_mem _ j)))).trans (d.minus j),
   (eq _ (Finset.mem_insert_self ..)).trans d.key⟩

theorem gather_step (l : GatherLayout W b u r n) (d : Input b A h ids s)
    (ha : FitsTable w A) (hh : Fits w h) (hu : u.size ≤ (W.env 0).width)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width)
    (i : Fin r) (one : s 231 = 1) (index : s 233 = (i.val : ℤ)) :
    ∃ z, ExactRun W gatherBody s z (13+(rowTicks n+2)) (gatherTemps ∪ slice b n i) ∧
      GatheredAt b A h ids i z := by
  obtain ⟨t, pick, ready⟩ := select_exact l d i one index hu
  have dt := d.keep l (pick.frame.mono (ptr_sub ..))
  obtain ⟨v, row, plus, minus, key⟩ := row_exact (l.select i (ids i).1 (ids i).2)
    ready dt.args.cols (ha _) (ha _) hh wide wn
  have full := row.enlarge (show _ ⊆ gatherTemps ∪ slice b n i from
    Finset.union_subset_union Finset.subset_union_right (Finset.subset_insert ..))
  have first := pick.enlarge (show pointers ⊆ gatherTemps ∪ slice b n i from
    Finset.subset_union_left.trans Finset.subset_union_left)
  have fixed (j : ℕ) (hj : j < 234) : v j = s j := by
    apply (first.seq full).frame
    intro e
    rcases Finset.mem_union.mp e with e | e
    · rw [mem_gatherTemps] at e
      omega
    · have := l.high j (slice_sub _ _ i e)
      omega
  obtain ⟨lo, hi⟩ := l.label.slot i
  obtain ⟨z, putKey, stored⟩ := put_exact 239 227 233 (by decide)
    ((fixed 227 (by decide)).trans d.args.label) ((fixed 233 (by decide)).trans index)
    lo hi key ((pack_bits _ 0).trans wn)
  have keep : Disjoint (both (b.plus+i.val*n) (b.minus+i.val*n) n) {246,b.label+i.val} := by
    apply Finset.disjoint_left.mpr
    intro j hj he
    have hmem := both_sub _ _ _ i hj
    have := l.dest.above hmem
    have away := Finset.disjoint_left.mp l.distinct hmem
    have ne : j ≠ b.label+i.val := fun eq => away (eq.symm ▸ slot_mem _ i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    omega
  have sub : ({246,b.label+i.val} : Finset ℕ) ⊆ gatherTemps ∪ slice b n i :=
    Finset.insert_subset (Finset.mem_union_left _ (by decide))
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_insert_self ..)))
  exact ⟨z, first.seq (full.seq (putKey.enlarge sub)),
    keepRow plus (keep.mono_left Finset.subset_union_left) putKey.frame,
    keepRow minus (keep.mono_left Finset.subset_union_right) putKey.frame, stored⟩

theorem gather_exact (l : GatherLayout W b u r n) (d : Input b A h ids s)
    (ha : FitsTable w A) (hh : Fits w h) (hu : u.size ≤ (W.env 0).width)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width) :
    ∃ z, ExactRun W gatherText s z (gatherTicks r n) (gatherWrites b r n) ∧
      Material b A h ids z := by
  obtain ⟨z, path, done⟩ := scan_exact l.label.room l.label.len d.args.count
    (slice b n) (GatheredAt b A h ids) l.high gather_low (by decide)
    (slice_sub b n) l.slices (fun _ _ _ v eq => v.keep eq)
    (fun i _ fr => gather_step l (d.keep l fr) ha hh hu wide wn i)
  exact ⟨z, path, d.keep l path.frame, fun i => (done i).plus, fun i => (done i).minus,
    fun i => (done i).key⟩

theorem gather_run (l : GatherLayout W b u r n) (d : Input b A h ids s)
    (ha : FitsTable w A) (hh : Fits w h) (hu : u.size ≤ (W.env 0).width)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width) :
    Runs W gatherText s (gatherTicks r n) (gatherWrites b r n) (Material b A h ids) ∧
    PrefixIn gatherText s (gatherTicks r n) (gatherWrites b r n) := by
  obtain ⟨_, path, done⟩ := gather_exact l d ha hh hu wide wn
  exact ⟨path.runs done, path.writes⟩

#print axioms gatherText
#print axioms gatherTicks
#print axioms gather_run

end CVPRelease.LabelMaterial
