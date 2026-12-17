import ExactCVP.ReleaseMatVecBlocks

/-! # A row invariant for an initially arbitrary destination -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

open Chunks (Access)

variable {W : Window} {s u : Memory} {p q r m n w : ℕ} {a : ℤ}
  {D : Mat m n} {x : Vec n} {b ok : Bool}

def rowLog (p q r : ℕ) (a : ℤ) (D : Mat m n) (x : Vec n) (i : Fin m) : Log :=
  [none, none, none] ++ (dotLog (p+i.val*n) q (D i) x ++
    [none, none, some (.write (r+i.val) (product a D x i))])

theorem rowLog_length (p q r : ℕ) (a : ℤ) (D : Mat m n) (x : Vec n) (i : Fin m) :
    (rowLog p q r a D x i).length = rowTicks n := by
  rw [rowLog, List.length_append, List.length_append, dotLog_length]
  rfl

structure Rows (p q r : ℕ) (a : ℤ) (D : Mat m n) (x : Vec n) (k : ℕ) (s : Memory) : Prop where
  ready : Ready p q r a D x s
  live : Outer s k
  done : ∀ i : Fin m, k ≤ i.val → s (r+i.val) = product a D x i

theorem loop_ctrl (r m : ℕ) : ctl ∈ loopWrites r m :=
  Finset.mem_union_left _ (mem_controlWrites.mpr (.inr rfl))

theorem Rows.control {k : ℕ} (h : Rows p q r a D x k s) (lay : Layout W p q r m n) :
    Rows p q r a D x k (s.update ctl 1) := by
  have fr := (SameOutside.refl _ s).update (loop_ctrl r m) 1
  have eq : ctl = 256 := rfl
  refine ⟨h.ready.keep lay fr (by simp [eq, Finsupp.update_apply]), ?_, ?_⟩
  · constructor <;> simp [eq, Finsupp.update_apply, h.live.count, h.live.one]
  · intro i hi
    have ne : r+i.val ≠ ctl := (lay.slot i).1.ne'
    simp [Finsupp.update_apply, ne, h.done i hi]

theorem Rows.round (i : Fin m) (h : Rows p q r a D x (i.val+1) s)
    (lay : Layout W p q r m n) (hd : FitsTable w D) (hx : Fits w x)
    (ha : bits a ≤ w+1) (hw : 3*w ≤ W.width) :
    (∃ u, ExactRun W rowBody s u (rowTicks n) (loopWrites r m) ∧ Rows p q r a D x i.val u) ∧
    Observed rowBody s (rowLog p q r a D x i) := by
  have wide := lay.width hw
  unfold outWidth at wide
  have ww : sumWidth w n ≤ (W.env 0).width := by unfold sumWidth; omega
  obtain ⟨v, select, live, ptr⟩ := select_exact i lay h.ready h.live
  have ready := h.ready.keep lay
    (select.frame.mono (rowScratch_sub.trans Finset.subset_union_left))
    (select.frame 28 (by simp [rowScratch]))
  have input : EdgeInput (p+i.val*n) q (D i) x v :=
    ⟨ptr, ready.vector, ready.cols, ready.data i, ready.reply⟩
  obtain ⟨z, dot, value, log⟩ := dot_exact (lay.row i) input (hd i) hx ww
  have outer := live.keep dot.frame
  have dst := (dot.frame 214 (by rw [mem_edgeWrites]; omega)).trans ready.dest
  have fac := (dot.frame 200 (by rw [mem_edgeWrites]; omega)).trans ready.factor
  have wz : bits (dotProduct (D i) x) ≤ 2*w+n.size := image_bits hd hx i
  have prod : bits (a * dotProduct (D i) x) ≤ (W.env 0).width :=
    (bits_mul_bound ..).trans (by omega)
  obtain ⟨u, put, stored, obs⟩ := emit_exact i lay dst outer.count fac value
    (by omega) (by omega) prod
  constructor
  · have sub : controlWrites ⊆ cellWrites (r+i.val) := Finset.subset_insert ..
    have putSub : ({22, 29, r+i.val} : Finset ℕ) ⊆ cellWrites (r+i.val) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [cellWrites, Finset.mem_insert, mem_controlWrites]
      omega
    have cell := (select.enlarge (rowScratch_sub.trans sub)).seq
      ((dot.enlarge (edge_subset.trans sub)).seq (put.enlarge putSub))
    have path := cell.enlarge (slot_sub r i)
    have high := (lay.slot i).1
    have untouched (j : ℕ) (lo : 25 ≤ j) (hi : j ≤ 28) := put.frame j (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)
    have vec : u 28 = s 28 := (untouched 28 (by decide) (by decide)).trans
      ((dot.frame 28 (by rw [mem_edgeWrites]; omega)).trans (select.frame 28 (by simp [rowScratch])))
    refine ⟨u, path, h.ready.keep lay path.frame vec,
      ⟨(untouched 25 (by decide) (by decide)).trans outer.one,
       (untouched 26 (by decide) (by decide)).trans outer.count⟩, ?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      exact stored
    · have ne : j.val ≠ i.val := fun e => eq (Fin.ext e)
      have free : r+j.val ∉ cellWrites (r+i.val) := by
        rw [cellWrites, Finset.mem_insert, mem_controlWrites]
        omega
      exact (cell.frame _ free).trans (h.done j (by omega))
  · have prep : Observed (block selectOps) s [none, none, none] :=
      Observed.ops _ (by simp [selectOps, Named.Op.lower]) rfl
    exact prep.seq select rfl (log.seq dot (dotLog_length ..) obs)

/-- The effective dimension is already installed. The failed path uses
this same proof with a matrix having no columns. -/
theorem rows_exact (lay : Layout W p q r m n) (ready : Ready p q r a D x s)
    (live : Outer s m) (hd : FitsTable w D) (hx : Fits w x)
    (ha : bits a ≤ w+1) (hw : 3*w ≤ W.width) :
    ∃ u, ExactRun W (.whilePos 26 rowBody) s u (m*(rowTicks n+3)+3) (loopWrites r m) ∧
      RowAt u r (product a D x) ∧
      Observed (.whilePos 26 rowBody) s (loopLog (rowLog p q r a D x) m le_rfl) := by
  have start : Rows p q r a D x m s := ⟨ready, live, fun i h => False.elim (by omega)⟩
  have step (j : ℕ) (v : Memory) (hj : j < m) (h : Rows p q r a D x (j+1) v) :=
    (Rows.round ⟨j, hj⟩ h lay hd hx ha hw).1
  obtain ⟨u, path, done, _⟩ := ExactRun.countdown (r := 26) (I := Rows p q r a D x)
    lay.room (loop_ctrl r m) lay.rows (fun _ _ h => h.live.count)
    (fun _ _ h => h.control lay) step start
  exact ⟨u, path, fun i => done.done i (Nat.zero_le _), Observed.countdown (reg := 26)
    (I := Rows p q r a D x) (rowLog_length p q r a D x) (fun _ _ h => h.live.count)
    (fun _ _ h => h.control lay) step (fun i _ h => (Rows.round i h lay hd hx ha hw).2) start⟩

#print axioms rows_exact

end CVPRelease.MatVec
