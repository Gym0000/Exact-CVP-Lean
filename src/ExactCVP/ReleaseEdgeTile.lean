import ExactCVP.ReleaseEdgeCell

/-!
# Full matrix writer

At outer count `n` all offsets at least `n` have been written. No condition
is imposed on any smaller offset. A fresh scalar loop is started at each
pair, with its own zeroing instructions and counted control transfers.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {m : Memory} {p q out T d w : ℕ} {X Y : IntTable T d}

structure Filling (p q out : ℕ) (X Y : IntTable T d) (n : ℕ) (m : Memory) : Prop where
  input : TileInput p q out X Y m
  live : Outer m n
  data : ∀ k : Fin (T*T), n ≤ k.val → m (out + k.val) = scores X Y k.divNat k.modNat
  last : ∀ h : n < T*T, LastCell p q out X Y ⟨n, h⟩ m

theorem tile_ctrl (out T : ℕ) : ctl ∈ tileWrites out T :=
  Finset.mem_union_left _ (mem_controlWrites.mpr (.inr rfl))

theorem Filling.control {n : ℕ} (s : Filling p q out X Y n m) (lay : TileLayout W p q out T d) :
    Filling p q out X Y n (m.update ctl 1) := by
  have fr := (SameOutside.refl (tileWrites out T) m).update (tile_ctrl out T) 1
  refine ⟨s.input.keep lay fr, ?_, ?_, fun h => (s.last h).control lay⟩
  · have eq : ctl = 256 := rfl
    constructor <;> simp [eq, Finsupp.update_apply, s.live.one, s.live.count]
  · intro k hk
    have ne : out + k.val ≠ ctl := (lay.slot k).1.ne'
    simp [Finsupp.update_apply, ne, s.data k hk]

theorem Filling.round {j : ℕ} (s : Filling p q out X Y (j+1) m)
    (lay : TileLayout W p q out T d) (hx : FitsTable w X) (hy : FitsTable w Y)
    (width : accWidth w d ≤ (W.env 0).width) (hj : j < T*T) :
    ∃ u, ExactRun W tileBody m u (pairTicks d) (tileWrites out T) ∧ Filling p q out X Y j u := by
  let k : Fin (T*T) := ⟨j, hj⟩
  obtain ⟨u, cell, live, last⟩ := cell_exact k lay s.input s.live hx hy width
  have path := cell.enlarge (cell_subset out k)
  refine ⟨u, path, s.input.keep lay path.frame, live, ?_, fun _ => last⟩
  intro r hr
  by_cases he : r = k
  · subst r
    exact last.stored
  · have diff : r.val ≠ k.val := fun e => he (Fin.ext e)
    have high := (lay.slot r).1
    have free : out + r.val ∉ cellWrites (out + k.val) := by
      rw [cellWrites, Finset.mem_insert, mem_controlWrites]
      omega
    rw [cell.frame _ free]
    exact s.data r (by change r.val ≠ j at diff; omega)

/-- Signed contents, payload bounds, descriptor preservation and exit
registers. After a nonempty tile the last call was on the first pair of
rows, so all three working pointers have returned to their bases. -/
structure Written (p q out w : ℕ) (X Y : IntTable T d) (m : Memory) : Prop where
  input : TileInput p q out X Y m
  matrix : TableAt m out (scores X Y)
  bound : ∀ i j : Fin T, bits (m (out + i.val*T + j.val)) ≤ accWidth w d
  outer : Outer m 0
  control : m ctl = 1
  reset : ∀ h : 0 < T, m 27 = (p : ℤ) ∧ m 28 = (q : ℤ) ∧ m 29 = (out : ℤ) ∧
    m 22 = Split.intEdge (X ⟨0, h⟩) (Y ⟨0, h⟩)

theorem Filling.finish (s : Filling p q out X Y 0 m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (ctrl : m ctl = 1) :
    Written p q out w X Y m := by
  have table : TableAt m out (scores X Y) :=
    tableAt_iff_flat.mpr fun k => s.data k (Nat.zero_le _)
  refine ⟨s.input, table, ?_, s.live, ctrl, ?_⟩
  · intro i j
    rw [table i j]
    exact scores_fit hx hy i j
  · intro ht
    have last := s.last (Nat.mul_pos ht ht)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using last.left
    · simpa using last.right
    · simpa using last.dest
    · simpa [scores, Fin.divNat, Fin.modNat] using last.scalar

/-- Full exact path of the fixed matrix writer. Neither dimension is
assumed positive. The initial countdown is computed from the side length. -/
theorem tile_exact_when_active (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : 0 < T → accWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W tileText m u (tileTicks T d) (tileWrites out T) ∧ Written p q out w X Y u := by
  obtain ⟨s, init, outer⟩ := tileInit_exact lay input.args.side
  have start := init.enlarge (show controlWrites ⊆ tileWrites out T from Finset.subset_union_left)
  have first : Filling p q out X Y (T*T) s := by
    refine ⟨input.keep lay start.frame, outer, ?_, ?_⟩
    · intro k hk
      omega
    · intro h
      omega
  obtain ⟨u, loop, done, ctrl⟩ := ExactRun.countdown (r := 26) (b := tileBody)
    (I := Filling p q out X Y) (ticks := pairTicks d) lay.room (tile_ctrl out T) lay.count_bound
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun j _ hj inv => inv.round lay hx hy (width (Nat.zero_lt_of_lt
      (Fin.divNat (⟨j, hj⟩ : Fin (T*T))).isLt)) hj) first
  exact ⟨u, start.seq loop, done.finish hx hy ctrl⟩

/-- Uniform width version for a caller with a budget independent of the loop test. -/
theorem tile_exact (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W tileText m u (tileTicks T d) (tileWrites out T) ∧ Written p q out w X Y u :=
  tile_exact_when_active lay input hx hy (fun _ => width)

/-- The composable library contract with the exact budget. -/
theorem tile_run (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    Runs W tileText m (tileTicks T d) (tileWrites out T) (Written p q out w X Y) := by
  obtain ⟨_, path, result⟩ := tile_exact lay input hx hy width
  exact path.runs result

/-- Uniform polynomial budget for callers. -/
theorem tile_run_bound (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    Runs W tileText m (19 * ((T^2+1)*(d+1))) (tileWrites out T) (Written p q out w X Y) :=
  (tile_run lay input hx hy width).mono (Finset.Subset.refl _) (tile_rate T d).2 (fun _ _ h => h)

/-- Actual placement and cost for the full matrix, with a frame for every
reachable prefix, not just the final memory. -/
theorem tile_placed (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered tileText) s.pc))
    (L : ℕ) (limit : s.pc + 34 ≤ L) :
    ∃ z : State, z.pc = s.pc + 34 ∧ z.halted = false ∧ Written p q out w X Y z.mem ∧
      Span W L P s z (tileTicks T d) ∧ z.time ≤ s.time + W.unit L * tileTicks T d ∧
      WritePrefix P s (tileTicks T d) (tileWrites out T) ∧
      ∀ k ≤ tileTicks T d, ∀ v ∈ (run P k s).support, SameOutside (tileWrites out T) m v.mem := by
  obtain ⟨_, path, result⟩ := tile_exact lay input hx hy width
  exact path.placed (post := Written p q out w X Y) result P s hm live code L limit

#print axioms tile_exact
#print axioms tile_run
#print axioms tile_run_bound
#print axioms tile_placed

end CVPRelease.Edge
