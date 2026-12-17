import ExactCVP.ReleasePickRowExecution

/-! Identification on the very tape supplied to the prepared reader. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)

/-- A full original reader tape. The caller supplies no cast or indexing equation. -/
structure Prepared (d r D k : ℕ) where
  A : Spec.Basis D (15*d+r)
  hk : k ≤ 15*d+r
  t : Fin D → ℚ
  Q : ℚ
  nOrig : ℕ
  i : ℕ
  J : ℕ
  xs : List (Fin (15*d+r-k) → ℤ)
  pos : 0 < xs.length
  M : Maps (15*d) r
  tape : Scalar.Tape (SeriesRows.prepare A hk t Q nOrig i J xs).count

namespace Prepared

variable {d r D k H Y : ℕ} (c : Prepared d r D k)

def reader := SeriesRows.prepare c.A c.hk c.t c.Q c.nOrig c.i c.J c.xs
def variance := Pick.qSq c.Q c.nOrig c.i

theorem length_eq :
    ReverseRAM.seriesLength c.A c.hk c.t c.xs c.pos c.variance c.nOrig c.J = c.reader.count := by
  unfold reader SeriesRows.prepare
  rw [dite_eq_left c.pos]
  rfl

def leaf : Leaf d r D k :=
  ⟨c.A,c.M,c.J,c.hk,c.t,c.variance,c.nOrig,c.xs,c.pos,Scalar.reindex c.length_eq.symm c.tape⟩

/-- Erasing the change of length expression leaves the entire list identical. -/
theorem tape_eq : List.ofFn c.leaf.tape = List.ofFn c.tape := by
  have aux {i j : ℕ} (e : i = j) (t : Scalar.Tape i) :
      List.ofFn (Scalar.reindex e t) = List.ofFn t := by
    cases e
    rfl
  exact aux c.length_eq.symm c.tape

theorem variance_pos (hq : 0 < c.Q) : 0 < c.leaf.V := by
  have hp := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hq : (0:ℝ) < c.Q)
  change 0 < Pick.qSq c.Q c.nOrig c.i
  rw [← Rat.cast_pos (K := ℝ), Pick.cast_qSq (Real.sq_sqrt (Rat.cast_nonneg.mpr hq.le)).symm]
  exact sq_pos_of_pos (Pick.q_pos hp _ _)

theorem precision_pos (hn : 0 < c.nOrig) : 1 ≤ c.leaf.p :=
  Nat.pow_pos hn

theorem input {a : Bases} {m : Memory} (arrays : Arrays c.leaf a m)
    (tags : Pilot.B.Tagged m a.src (List.ofFn c.tape)) : Input c.leaf a m :=
  input_iff.mpr ⟨arrays, by rw [c.tape_eq]; exact tags⟩

theorem reindex_pair {a b : ℕ} (e e' : a = b) (t : Scalar.Tape b) :
    Scalar.reindex e (Scalar.reindex e'.symm t) = t := by
  cases e
  rfl

/-- The RAM returns the coefficients. The mathematical shear of those
words is the prepared reader output on the unmodified caller tape. -/
theorem read_eq {a : Bases} {m : Memory} (out : Joined c.leaf a H Y m) :
    Shear.applyT c.M c.J (fun j => m (a.vec+j.val)) = c.reader.read c.M c.tape := by
  obtain ⟨e,read⟩ := ReverseRAM.series_read c.A c.hk c.t c.xs c.pos c.Q c.nOrig c.i c.J
  exact (read c.M (Scalar.reindex c.length_eq.symm c.tape) (c.leaf.reverse a) H Y m out.result).trans
    (congrArg (c.reader.read c.M) (reindex_pair e c.length_eq c.tape))

/-- The original tape has both exact list slices, even if no reverse
draw is made or the ticket succeeds in its first block. -/
theorem slices {a : Bases} {m : Memory} (tags : Pilot.B.Tagged m a.src (List.ofFn c.tape)) :
    let x := c.leaf
    (List.ofFn c.tape).take x.batch.first = List.ofFn x.batch.front ∧
    (List.ofFn c.tape).drop x.batch.first = List.ofFn x.problem.tape ∧
    Pilot.B.Tagged m a.src (List.ofFn x.batch.front) ∧
    Pilot.B.Tagged m (a.src + (c.nOrig^3+2)*Nat.clog 2 (Suffix.total x.tab))
      (List.ofFn x.problem.tape) := by
  intro x
  rw [← c.tape_eq] at tags ⊢
  have cut := (slice_iff (a := x.batch.first) (b := x.last) x.tape).mpr tags
  exact ⟨cut.take,cut.drop,cut.front,cut.back⟩

end Prepared

end CVPRelease.PickRow
