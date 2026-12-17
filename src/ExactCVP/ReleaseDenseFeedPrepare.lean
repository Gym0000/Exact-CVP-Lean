import ExactCVP.ReleaseDenseFeedCode

/-! # Word bounds and the register permutation -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open ScheduleRAM (Checked window wide)
open Transfers (loaded bounded)

variable {m n : ℕ} {d : Source m n} {s u v z : Memory} {o : Side}

/-- A bound for every scalar read by either order. Old scratch contents
and the magnitude of the external anchor are absent. -/
structure Bounds (d : Source m n) : Prop where
  num : m.size ≤ d.width
  rank : n.size ≤ d.width
  q : d.c.q.size ≤ d.width
  h : d.c.h.size ≤ d.width
  countX : d.xs.length.size ≤ d.width
  countY : d.ys.length.size ≤ d.width
  X : d.X.size ≤ d.width
  Y : d.Y.size ≤ d.width
  shift : d.shift.size ≤ d.width
  frontier : d.F.size ≤ d.width
  matrix : d.matrix.size ≤ d.width
  target : d.target.size ≤ d.width
  quota : (Meter.limit d.c n).size ≤ d.width

theorem Layout.bounds (l : Layout d) : Bounds d := by
  have f : d.F.size ≤ d.width := by unfold Source.width; omega
  have base {p k : ℕ} (b : Region d.F p k) : p.size ≤ d.width :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans b.bound)).trans f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, base l.xs, base l.ys, base l.shift, f,
    base l.matrix, base l.target, ?_⟩ <;> unfold Source.width <;> omega

theorem small {x i : ℕ} (eq : s i = (x : ℤ)) (h : x.size ≤ d.width) :
    bits (s i) ≤ d.width := by rw [eq]; exact h

theorem save_bounded (h : Words d s) (b : Bounds d) : bounded save d.width s := by
  simp only [bounded, save, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨small h.q b.q, small h.h b.h, small h.countX b.countX, small h.countY b.countY,
    small h.X b.X, small h.Y b.Y, small h.shift b.shift, small h.frontier b.frontier,
    small h.matrix b.matrix, small h.target b.target, small h.rank b.rank, small h.quota b.quota⟩

/-- After copying and adding, every source of the second transfer has
a known value. The first two original words remain in place. -/
structure Saved (d : Source m n) (u : Memory) : Prop where
  num : u 120 = (m : ℤ)
  rank : u 121 = (n : ℤ)
  q : u 22 = (d.c.q : ℤ)
  h : u 23 = (d.c.h : ℤ)
  countX : u 24 = (d.xs.length : ℤ)
  countY : u 25 = (d.ys.length : ℤ)
  X : u 26 = (d.X : ℤ)
  Y : u 27 = (d.Y : ℤ)
  shift : u 28 = (d.shift : ℤ)
  frontier : u 29 = (d.F : ℤ)
  matrix : u 30 = (d.matrix : ℤ)
  target : u 182 = (d.target : ℤ)
  cols : u 101 = (n : ℤ)
  quota : u 102 = (Meter.limit d.c n : ℤ)
  base : u 104 = ((d.F+m : ℕ) : ℤ)

theorem advance_checked (h : Words d s) (b : Bounds d)
    (r : Checked d.width (Transfers.ops save) s u (Transfers.touched save))
    (load : loaded save s u) :
    ∃ v, Checked d.width advance u v {104} ∧ Saved d v := by
  have num := (r.frame 120 (by decide)).trans h.num
  have rank := (r.frame 121 (by decide)).trans h.rank
  have frontier := (r.frame 129 (by decide)).trans h.frontier
  have wm := wide b.num
  have wf := wide b.frontier
  let v := u.update 104 ((d.F+m : ℕ) : ℤ)
  have add : Checked d.width advance u v {104} := by
    constructor
    · simp [advance, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
        instruction, operands, memoryAddresses, num, frontier, wm, wf]
      simp [window]
    · simp [advance, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, writeAddress]
    · simp [v, advance, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, eval, frontier, num]
  simp only [loaded, save, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at load
  obtain ⟨q, a, x, y, X, Y, off, f, mat, tgt, cols, quota⟩ := load
  refine ⟨v, add, ?_⟩
  constructor
  all_goals try rw [add.frame _ (by decide)]
  exacts [num, rank, q.trans h.q, a.trans h.h, x.trans h.countX, y.trans h.countY,
    X.trans h.X, Y.trans h.Y, off.trans h.shift, f.trans h.frontier,
    mat.trans h.matrix, tgt.trans h.target, cols.trans h.rank, quota.trans h.quota,
    by simp [v, Finsupp.update_apply]]

theorem Saved.bounded (h : Saved d u) (b : Bounds d) (o : Side) :
    Transfers.bounded (install o) d.width u := by
  have x := small h.countX b.countX
  have y := small h.countY b.countY
  have X := small h.X b.X
  have Y := small h.Y b.Y
  have f := small h.frontier b.frontier
  have t := small h.target b.target
  simp only [Transfers.bounded, install, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  cases o
  · exact ⟨x, X, x, y, small h.h b.h, small h.q b.q, small h.matrix b.matrix,
      t, f, X, Y, small h.shift b.shift⟩
  · exact ⟨y, Y, y, x, small h.h b.h, small h.q b.q, small h.matrix b.matrix,
      f, t, Y, X, small h.shift b.shift⟩

structure Installed (d : Source m n) (o : Side) (z : Memory) : Prop where
  ports : GroupGate.Ports (d.gate o) z
  worker : BucketDraw.Entry z (d.gate o).u n (d.gate o).Q (d.gate o).rows (d.gate o).p
  target : z 182 = (d.target : ℤ)

theorem Saved.install (h : Saved d u)
    (r : Checked d.width (Transfers.ops (DenseFeed.install o)) u v
      (Transfers.touched (DenseFeed.install o)))
    (load : loaded (DenseFeed.install o) u v) : Installed d o v := by
  have keep (i : ℕ) (hi : i = 120 ∨ i = 121 ∨ i = 101 ∨ i = 102 ∨ i = 104 ∨ i = 182) :
      v i = u i := by
    apply r.frame
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> cases o <;> decide
  have num := (keep 120 (by decide)).trans h.num
  have rank := (keep 121 (by decide)).trans h.rank
  have cols := (keep 101 (by decide)).trans h.cols
  have quota := (keep 102 (by decide)).trans h.quota
  have base := (keep 104 (by decide)).trans h.base
  have target := (keep 182 (by decide)).trans h.target
  simp only [loaded, DenseFeed.install, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true] at load
  obtain ⟨count, rows, x, y, a, q, mat, t₁, t₂, X, Y, off⟩ := load
  cases o
  · exact ⟨⟨num, rank, x.trans h.countX, y.trans h.countY, a.trans h.h, q.trans h.q,
        mat.trans h.matrix, t₁.trans h.target, t₂.trans h.frontier, X.trans h.X,
        Y.trans h.Y, off.trans h.shift⟩,
      ⟨count.trans h.countX, cols, quota, rows.trans h.X, base⟩, target⟩
  · exact ⟨⟨num, rank, x.trans h.countY, y.trans h.countX, a.trans h.h, q.trans h.q,
        mat.trans h.matrix, t₁.trans h.frontier, t₂.trans h.target, X.trans h.Y,
        Y.trans h.X, off.trans h.shift⟩,
      ⟨count.trans h.countY, cols, quota, rows.trans h.Y, base⟩, target⟩

theorem Installed.keep (h : Installed d o v)
    (r : Checked d.width (zeroOps unusedRegs) v z (zeroWrites unusedRegs)) :
    Installed d o z := by
  have same (i : ℕ) (hi : i ≤ 131 ∨ i = 182) : z i = v i := by
    apply r.frame
    rw [zeroWrites_iff, Unused]
    omega
  refine ⟨h.ports.keep (fun i _ hi => same i (.inl hi)), ?_,
    (same 182 (by decide)).trans h.target⟩
  constructor <;> rw [same _ (by decide)]
  exacts [h.worker.count, h.worker.rank, h.worker.quota, h.worker.rows, h.worker.base]

#print axioms Layout.bounds
#print axioms advance_checked
#print axioms Saved.install
#print axioms Installed.keep
end CVPRelease.DenseFeed
