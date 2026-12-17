import ExactCVP.ReleaseIncumbentRows

/-! # Exact backward scan of three signed rows -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

variable {P Q R : ℕ}

theorem square_exact {x y z v : ℤ} {k : ℕ} (room : 256 < W.hi)
    (live : Live m k v) (hx : m 23 = x) (hy : m 24 = y) (hz : m 25 = z)
    (wx : bits x ≤ w) (wy : bits y ≤ w) (wz : bits z ≤ w)
    (wv : bits v ≤ (W.env 0).width) (width : 2*w+4 ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block squareOps) m u 4 loopWrites ∧ Live u k (square x y z + v) := by
  obtain ⟨pair, triple, sq⟩ := square_bits wx wy wz
  unfold square at sq
  have safe : safeBlock W squareOps m := by
    simp [squareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, hx, hy, hz, live.acc, wv]
    omega
  have dest : writesIn loopWrites squareOps m := by
    simp [squareOps, writesIn, Named.Op.lower, Op.writeAddress, mem_loop]
  refine ⟨_, ExactRun.ofBlock _ safe dest, ?_⟩
  constructor <;> simp [squareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    live.one, live.count, live.acc, hx, hy, hz, square]

structure Scan (J : Split.IntInput a b c d) (p : TripleIndex a b c)
    (P Q R k : ℕ) (m : Memory) : Prop where
  src : Source J p P Q R m
  live : Live m k (suffix J p k)

theorem Scan.control {k : ℕ} (h : Scan J p P Q R k m) (high : High P Q R) :
    Scan J p P Q R k (m.update 256 1) := by
  have fr := (SameOutside.refl loopWrites m).update (a := 256) (by decide) 1
  refine ⟨h.src.keep high fr, ?_⟩
  constructor <;> simp [Finsupp.update_apply, h.live.one, h.live.count, h.live.acc]

theorem Scan.round {k : ℕ} (h : Scan J p P Q R (k+1) m) (hk : k < d)
    (room : Room W d P Q R) (fits : Fits J w) (wide : keyWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W body m u 11 loopWrites ∧ Scan J p P Q R k u := by
  let i : Fin d := ⟨k,hk⟩
  have wt : 2*w+4 ≤ (W.env 0).width := (Nat.le_add_right ..).trans wide
  obtain ⟨s, loads, live, x, y, z⟩ := read_exact i room h.src h.live fits (by omega)
  obtain ⟨u, add, acc⟩ := square_exact room.top live x y z (fits.x _ i) (fits.y _ i)
    (fits.z _ i) ((fits.suffix_bits _ _).trans wide) wt
  have path := loads.seq add
  refine ⟨u, path, h.src.keep room.high path.frame, ?_⟩
  rw [show k = i.val from rfl, suffix_step J p i]
  exact acc

/-- The loop is empty for d = 0. In that case only initialization and
the failed test with its control transfer are charged. -/
theorem score_exact (room : Room W d P Q R) (src : Source J p P Q R m)
    (dim : m 133 = (d : ℤ)) (fits : Fits J w) (wide : keyWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W scoreText m u (scoreTicks d) loopWrites ∧
      u 22 = J.cost p ∧ u 21 = 0 ∧ u 256 = 1 := by
  obtain ⟨s, init, live⟩ := start_exact room dim
  have start : Scan J p P Q R d s :=
    ⟨src.keep room.high init.frame, by rw [suffix_start]; exact live⟩
  have hd := (Nat.le_add_left ..).trans room.pe
  obtain ⟨u, path, done, ctrl⟩ := ExactRun.countdown (r := r[21]) (b := body)
    (I := Scan J p P Q R) (ticks := 11) (E := loopWrites) room.top (by decide) hd
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control room.high)
    (fun _ _ hk inv => inv.round hk room fits wide) start
  exact ⟨u, init.seq path, done.live.acc.trans (suffix_end ..),
    by simpa using done.live.count, ctrl⟩

/-- Score a lifted candidate, keeping both the indices and the old cache. -/
theorem recompute (lay : Layout W a b c d T X Y Z w) (fits : Fits J w)
    (args : Args d X Y Z g m) (rows : Rows J X Y Z m) (hp : Lifted p m) :
    ∃ u, ExactRun W (.seq (block pointerOps) scoreText) m u (6 + scoreTicks d) work ∧
      Lifted p u ∧ u 22 = J.cost p := by
  obtain ⟨room,s,ptr,src⟩ := pointer_exact lay args rows hp
  have dim := (ptr.frame 133 (by decide)).trans args.dim
  obtain ⟨u,path,hval,_⟩ := score_exact room src dim fits (Nat.le_of_succ_le lay.width)
  have both := ptr.seq (path.enlarge (F := work) (by decide))
  exact ⟨u,both,hp.keep both.frame,hval⟩

#print axioms score_exact
#print axioms recompute

end CVPRelease.Incumbent
