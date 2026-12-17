import ExactCVP.ReleaseEdgeAccess

/-! # Exact loads and stores of the scalar and matrix texts -/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Chunks (Access Follows indirect blockLog)
open Split (IntTable)

variable {W : Window} {m : Memory} {p q out T d w : ℕ}
  {x y : Fin d → ℤ} {X Y : IntTable T d}

/-- Three direct operations, the two reads, then four arithmetic operations. -/
def coordinateLog (p q : ℕ) (x y : Fin d → ℤ) (i : Fin d) : Log :=
  [none, none, none, some (.read (p+i.val) (x i)), some (.read (q+i.val) (y i)),
   none, none, none, none]

def edgeLog (p q : ℕ) (x y : Fin d → ℤ) : Log :=
  [none, none, none] ++ loopLog (coordinateLog p q x y) d le_rfl

theorem edgeLog_length (p q : ℕ) (x y : Fin d → ℤ) : (edgeLog p q x y).length = edgeTicks d := by
  rw [edgeLog, List.length_append, loopLog_length (ticks := 9) (fun _ => rfl)]
  rfl

theorem coordinate_accesses (i : Fin d) (lay : RowLayout W p q d)
    (s : Scanning p q x y (i.val+1) m) (hx : Fits w x) (hy : Fits w y)
    (width : accWidth w d ≤ (W.env 0).width) :
    Observed edgeBody m (coordinateLog p q x y i) := by
  have ww : w ≤ (W.env 0).width := by unfold accWidth at width; omega
  obtain ⟨u, load, _⟩ := load_exact i lay s.input s.live ((hx i).trans ww) ((hy i).trans ww)
  have reads : Observed (block loadOps) m [none, none, none,
      some (.read (p+i.val) (x i)), some (.read (q+i.val) (y i))] := by
    apply Observed.ops _ (by simp [loadOps, Named.Op.lower])
    obtain ⟨⟨lp, _⟩, ⟨lq, _⟩⟩ := lay.addresses i
    have ep : ((p : ℤ) + i.val).toNat = p + i.val := by omega
    have eq : ((q : ℤ) + i.val).toNat = q + i.val := by omega
    have p21 : p + i.val ≠ 21 := by omega
    have p23 : p + i.val ≠ 23 := by omega
    have p24 : p + i.val ≠ 24 := by omega
    have q21 : q + i.val ≠ 21 := by omega
    have q23 : q + i.val ≠ 23 := by omega
    have q24 : q + i.val ≠ 24 := by omega
    simp [loadOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
      Finsupp.update_apply, s.live.one, s.live.count, s.input.left, s.input.right, ep, eq,
      p21, p23, p24, q21, q23, q24, s.input.xs i, s.input.ys i]
  have adds : Observed (block addOps) u [none, none, none, none] :=
    Observed.ops _ (by simp [addOps, Named.Op.lower]) rfl
  exact reads.seq load rfl adds

/-- For any placed scalar execution there are exactly two indirect reads
per coordinate in descending order. No indirect stores occur. -/
theorem edge_accesses (lay : RowLayout W p q d) (input : EdgeInput p q x y m)
    (hx : Fits w x) (hy : Fits w y) (width : accWidth w d ≤ (W.env 0).width) :
    Observed edgeText m (edgeLog p q x y) := by
  obtain ⟨u, init, live⟩ := zero_exact lay input.dim
  have start : Scanning p q x y d u :=
    ⟨input.keep lay init.frame, by rw [suffix_start]; exact live⟩
  have first : Observed (block zeroOps) m [none, none, none] :=
    Observed.ops _ (by simp [zeroOps, Named.Op.lower]) rfl
  exact first.seq init rfl (Observed.countdown (reg := 21) (I := Scanning p q x y)
    (f := coordinateLog p q x y) (ticks := 9) (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.round lay hx hy width hj)
    (fun i _ inv => coordinate_accesses i lay inv hx hy width) start)

/-- Eight direct instructions set up the two row pointers. The single store
is after the scalar return and computation of the output address. -/
def cellLog (p q out : ℕ) (X Y : IntTable T d) (k : Fin (T*T)) : Log :=
  List.replicate 8 none ++
    (edgeLog (p + k.divNat.val*d) (q + k.modNat.val*d) (X k.divNat) (Y k.modNat) ++
     [none, some (.write (out + k.val) (scores X Y k.divNat k.modNat))])

def tileLog (p q out : ℕ) (X Y : IntTable T d) : Log :=
  [none, none] ++ loopLog (cellLog p q out X Y) (T*T) le_rfl

theorem cellLog_length (p q out : ℕ) (X Y : IntTable T d) (k : Fin (T*T)) :
    (cellLog p q out X Y k).length = pairTicks d := by
  rw [cellLog, List.length_append, List.length_replicate, List.length_append, edgeLog_length]
  rfl

theorem tileLog_length (p q out : ℕ) (X Y : IntTable T d) :
    (tileLog p q out X Y).length = tileTicks T d := by
  rw [tileLog, List.length_append, loopLog_length (cellLog_length p q out X Y)]
  rfl

theorem cell_accesses (k : Fin (T*T)) (lay : TileLayout W p q out T d)
    (s : Filling p q out X Y (k.val+1) m) (hx : FitsTable w X) (hy : FitsTable w Y)
    (width : accWidth w d ≤ (W.env 0).width) :
    Observed tileBody m (cellLog p q out X Y k) := by
  obtain ⟨a, pair, _⟩ := pair_exact k lay s.input.args.side s.live
  have decode : Observed (block pairOps) m [none, none, none, none] :=
    Observed.ops _ (by simp [pairOps, Named.Op.lower]) rfl
  have addr : Observed (block rowOps) a [none, none, none, none] :=
    Observed.ops _ (by simp [rowOps, Named.Op.lower]) rfl
  have prep := decode.seq pair rfl addr
  obtain ⟨v, path, outer, input, args⟩ := prepare_exact k lay s.input s.live
  have reads := edge_accesses (lay.rows _ _) args (hx _) (hy _) width
  obtain ⟨u, call, scored⟩ := edge_exact (lay.rows _ _) args (hx _) (hy _) width
  have count := (outer.keep call.frame).count
  have dest := (call.frame 204 (by rw [mem_edgeWrites]; omega)).trans input.args.dest
  have store : Observed (block putOps) u
      [none, some (.write (out + k.val) (scores X Y k.divNat k.modNat))] := by
    apply Observed.ops _ (by simp [putOps, Named.Op.lower])
    have eff : ((out : ℤ) + k.val).toNat = out + k.val := by omega
    simp [putOps, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
      Finsupp.update_apply, dest, count, eff, scored.value, scores]
  exact prep.seq path rfl (reads.seq call (edgeLog_length ..) store)

/-- The entire opcode-by-opcode schedule. In particular, every pair consumes
exactly its two rows and writes once to its own slot. The same program is
observed throughout, including both nested control loops. -/
theorem tile_accesses (lay : TileLayout W p q out T d) (input : TileInput p q out X Y m)
    (hx : FitsTable w X) (hy : FitsTable w Y) (width : accWidth w d ≤ (W.env 0).width) :
    Observed tileText m (tileLog p q out X Y) := by
  obtain ⟨u, init, outer⟩ := tileInit_exact lay input.args.side
  have start : Filling p q out X Y (T*T) u := by
    refine ⟨input.keep lay (init.frame.mono Finset.subset_union_left), outer, ?_, ?_⟩
    · intro k hk
      omega
    · intro h
      omega
  have first : Observed (block tileInit) m [none, none] :=
    Observed.ops _ (by simp [tileInit, Named.Op.lower]) rfl
  exact first.seq init rfl (Observed.countdown (reg := 26) (I := Filling p q out X Y)
    (cellLog_length p q out X Y) (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.round lay hx hy width hj)
    (fun k _ inv => cell_accesses k lay inv hx hy width) start)

#print axioms edge_accesses
#print axioms tile_accesses

end CVPRelease.Edge
