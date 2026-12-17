import ExactCVP.ReleaseEdgeTileSteps

/-!
# A complete matrix iteration

The scalar call is embedded between the address computation and a single
store. The cell-level frame is strong enough to compose with either earlier
or later output cells without any assumption about their contents.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {m u : Memory} {p q out T d w : ℕ} {X Y : IntTable T d}

/-- Scratch registers immediately following a completed store. -/
structure LastCell (p q out : ℕ) (X Y : IntTable T d) (k : Fin (T*T)) (m : Memory) : Prop where
  left : m 27 = ((p + k.divNat.val*d : ℕ) : ℤ)
  right : m 28 = ((q + k.modNat.val*d : ℕ) : ℤ)
  dest : m 29 = ((out + k.val : ℕ) : ℤ)
  scalar : m 22 = scores X Y k.divNat k.modNat
  stored : m (out + k.val) = scores X Y k.divNat k.modNat

theorem LastCell.control {k : Fin (T*T)} (h : LastCell p q out X Y k m)
    (lay : TileLayout W p q out T d) : LastCell p q out X Y k (m.update ctl 1) := by
  have ne : out + k.val ≠ 256 := (lay.slot k).1.ne'
  have eq : ctl = 256 := rfl
  constructor <;> simp [eq, Finsupp.update_apply, ne, h.left, h.right, h.dest, h.scalar, h.stored]

theorem TileInput.select (h : TileInput p q out X Y m) (i j : Fin T)
    (hi : m 27 = ((p + i.val*d : ℕ) : ℤ)) (hj : m 28 = ((q + j.val*d : ℕ) : ℤ)) :
    EdgeInput (p + i.val*d) (q + j.val*d) (X i) (Y j) m :=
  ⟨hi, hj, h.args.dim, h.xs i, h.ys j⟩

theorem prepare_exact (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (input : TileInput p q out X Y m) (live : Outer m (k.val+1)) :
    ∃ u, ExactRun W (.seq (block pairOps) (block rowOps)) m u 8 controlWrites ∧
      Outer u k.val ∧ TileInput p q out X Y u ∧
      EdgeInput (p + k.divNat.val*d) (q + k.modNat.val*d) (X k.divNat) (Y k.modNat) u := by
  obtain ⟨s, pair, outer, i, j⟩ := pair_exact k lay input.args.side live
  have mid := input.keep lay (pair.frame.mono Finset.subset_union_left)
  obtain ⟨v, rows, next, left, right⟩ := row_exact _ _ lay mid.args outer i j
  have ready := mid.keep lay (rows.frame.mono Finset.subset_union_left)
  exact ⟨v, pair.seq rows, next, ready, ready.select _ _ left right⟩

/-- One exact invocation of `edgeText` followed by the store. The output
register in the scalar contract is the actual source of the store. -/
theorem scorePut_exact (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (input : TileInput p q out X Y m) (live : Outer m k.val)
    (args : EdgeInput (p + k.divNat.val*d) (q + k.modNat.val*d) (X k.divNat) (Y k.modNat) m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W (.seq edgeText (block putOps)) m u (edgeTicks d + 2)
      (cellWrites (out + k.val)) ∧ Outer u k.val ∧ LastCell p q out X Y k u := by
  obtain ⟨s, edge, scored⟩ := edge_exact (lay.rows _ _) args (hx _) (hy _) width
  have outer := live.keep edge.frame
  have dest := (edge.frame 204 (by rw [mem_edgeWrites]; omega)).trans input.args.dest
  obtain ⟨v, put, addr, data⟩ := put_exact k lay dest outer.count scored.value
    ((score_bits (hx _) (hy _)).trans width)
  have sub : controlWrites ⊆ cellWrites (out + k.val) := Finset.subset_insert ..
  have putSub : ({29, out + k.val} : Finset ℕ) ⊆ cellWrites (out + k.val) := by
    apply Finset.insert_subset
    · exact sub (mem_controlWrites.mpr (by omega))
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  have path := (edge.enlarge (edge_subset.trans sub)).seq (put.enlarge putSub)
  have hi := (lay.slot k).1
  have keep (a : ℕ) (ha : a < 29) : v a = s a := by
    apply put.frame
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨v, path, ⟨(keep 25 (by decide)).trans outer.one, (keep 26 (by decide)).trans outer.count⟩,
    (keep 27 (by decide)).trans scored.input.left, (keep 28 (by decide)).trans scored.input.right,
    addr, (keep 22 (by decide)).trans scored.value, data⟩

/-- One arbitrary ordered pair. Only this output cell and the documented
low working registers can be changed at any prefix of the body. -/
theorem cell_exact (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (input : TileInput p q out X Y m) (live : Outer m (k.val+1))
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W tileBody m u (pairTicks d) (cellWrites (out + k.val)) ∧
      Outer u k.val ∧ LastCell p q out X Y k u := by
  obtain ⟨s, prep, outer, mid, args⟩ := prepare_exact k lay input live
  obtain ⟨v, call, next, last⟩ := scorePut_exact k lay mid outer args hx hy width
  exact ⟨v, (prep.enlarge (Finset.subset_insert ..)).seq call, next, last⟩

theorem cell_run (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (input : TileInput p q out X Y m) (live : Outer m (k.val+1))
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    Runs W tileBody m (pairTicks d) (cellWrites (out + k.val))
      (fun u => TileInput p q out X Y u ∧ Outer u k.val ∧ LastCell p q out X Y k u) := by
  obtain ⟨_, path, next, last⟩ := cell_exact k lay input live hx hy width
  exact path.runs ⟨input.keep lay (path.frame.mono (cell_subset out k)), next, last⟩

#print axioms cell_exact
#print axioms cell_run

end CVPRelease.Edge
