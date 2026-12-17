import ExactCVP.ReleaseFixedGrowthSpace

/-!
# The child read at a physical pop

The ordinal of the popped record is one more than the loop index. Its
reachable table gives both the signed register count and the actual
nonempty reader. The cut in that reader is recomputed on the widened
basis, so the identity of the reindexed child is needed before dispatch.
-/

namespace CVPRelease.FixedGrowth

open LinftySVP.Algorithm (Program State)
open RiseLoop (Input Request)
open GramCore (Data Column)
open ForestLoop (Batch)
open SpineBudget (Original rowLimit levelLimit markLimit)
open SpineLaw (Table)
open AuxEntry (Valid)
open AuxRequest (job)
open AuxSeal (args child step)

variable {m n d a L i unit : ℕ} {x : Input m n} {X : Data m n} {y : Column m}
    {margin : ℚ} {P : Program} {v u : State} {hi : i+1 < x.frames.length} {xs : Table}

theorem rows_eq (x : Input m n) (X : Data m n) (y : Column m)
    (i : ℕ) (hi : i+1 < x.frames.length) (xs : Table) (u : State) :
    (job x X y i hi xs u).rows.length = xs.length := by
  rw [AuxEntry.Job.rows_length]
  exact List.length_map _

/-- The local cast in the job and the cast in the supported reader agree
on the entire ordered list, including zero-length coordinate vectors. -/
theorem child_eq (ok : Valid (job x X y i hi xs u)) :
    child ok = ReaderPrice.auxRows x.A x.frames[i+1] xs := by
  rw [AuxSeal.child_cast]
  exact congrArg (EmitCast.childRows _ _ _) (SpineLaw.read_reindex
    (SpineLaw.child_rank ok.ctx) xs).symm

theorem child_length (ok : Valid (job x X y i hi xs u)) : (child ok).length = xs.length := by
  rw [AuxSeal.child_eq, SpineLaw.reindex, List.length_map, rows_eq]

variable (cert : Original x.A x.t x.variance margin d a L x.frames.reverse)
    (req : Request x P v unit i hi xs u)

include cert req

/-- Both counts refer to the reached table. The sign bit is included in
the actual counter at 168 and in the integer supplied to publication. -/
theorem counts (X : Data m n) (y : Column m) :
    let j := job x X y i hi xs u
    j.rows.length ≤ rowLimit n d ∧ j.rows.length.size ≤ 10*n+11 ∧
    u.mem 168 = (j.rows.length : ℤ) ∧
    ScalarBounds.signedBits (u.mem 168) ≤ 10*n+12 ∧
    ScalarBounds.signedBits (j.rows.length : ℤ) ≤ 10*n+12 := by
  have sup := RisePrice.supported (x := x) cert.positive cert.allowed hi req.member
  have len := sup.count.trans (RisePrice.count_le ..)
  dsimp only
  rw [rows_eq, req.bank.table.count, RisePrice.signed_eq, Setup.bits_nat]
  exact ⟨sup.rows, len, rfl, Nat.succ_le_succ len, Nat.succ_le_succ len⟩

/-- Recover the tape length at the actual post-chart address. The estimate
is conditional only on the test performed by the forest switch. -/
theorem reader (ok : Valid (job x X y i hi xs u)) :
    let j := job x X y i hi xs u
    (args ok).j + 1 ≤ levelLimit n ∧
    ∀ ne : 0 < (child ok).length,
      let q := FreshForest.reader (args ok) j.basis j.point j.cur.variance (child ok) ne
      ReaderPrice.Estimate n L q ∧ q.reader.count ≤ markLimit n L ∧
      q.reader.count = (SpineLaw.marks (Projector.image x.A j.cur.start)
        j.point j.cur.variance n j.cur.result xs).bits := by
  intro j
  have live : ReaderPrice.Interval x.A x.t x.frames (i+1) x.frames[i+1] xs :=
    ⟨List.getElem?_eq_getElem hi, req.member⟩
  have priced := ReaderPrice.auxiliary cert live (AuxSeal.next ok + 8)
  refine ⟨(ReaderPrice.signed_prefix cert live).fields.level, ?_⟩
  rw [child_eq ok]
  intro ne q
  obtain ⟨estimate, _, _, eq⟩ := priced.2.2.2 ne
  exact ⟨estimate, estimate.marks, eq⟩

/-- Each call uses the reserve selected by its own child count. -/
theorem step_le (ok : Valid (job x X y i hi xs u)) :
    step ok ≤ ((args ok).arrivals + (args ok).cap + 1)*treeUnit n L := by
  obtain ⟨levels, tape⟩ := reader cert req ok
  let t := Batch.fromArgs (args ok)
  have dim : t.n ≤ n := rank_le (job x X y i hi xs u)
  have depth : t.j ≤ levelLimit n := (Nat.le_succ _).trans levels
  unfold step ForestSwitch.step
  dsimp only
  split
  · next ne => exact fresh_le (t := t) dim depth (tape ne).2.1
  · exact vacant_le dim depth L

/-- Repetitions multiply only the reservation of a single tree. The
output slots and the total tree volume use the same residual rank. -/
theorem repeated (ok : Valid (job x X y i hi xs u)) :
    (args ok).slots ≤ rowLimit n d ∧
    (args ok).reps * step ok ≤ rowLimit n d * (3 * treeUnit n L) := by
  have e := RisePrice.emission (x := x) cert.positive cert.allowed hi (AuxSeal.next ok + 8)
  have volume : SpineBudget.volume (args ok) ≤ rowLimit n d * 3 :=
    e.volume_le.trans (Nat.mul_le_mul_right 3 (e.slots.symm.trans_le e.slots_le))
  refine ⟨e.slots_le, ?_⟩
  apply (Nat.mul_le_mul_left (args ok).reps (step_le cert req ok)).trans
  rw [← Nat.mul_assoc, Nat.mul_comm (args ok).reps, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ volume

#print axioms rows_eq
#print axioms child_eq
#print axioms child_length
#print axioms counts
#print axioms reader
#print axioms step_le
#print axioms repeated

end CVPRelease.FixedGrowth
