import ExactCVP.ReleaseDedupPayloadOrder

/-! # Physical return, prefix protection and a polynomial bit-time charge -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LinftySVP.Algorithm.Structured renaming At → AtPC

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}
variable {P : Prog} {t : CPU} {L q b : ℕ}

def rate (m w : ℕ) := DistinctRows.rate m w m + 31

theorem ticks_formula (r m w : ℕ) :
    ticks r m w = 71 + 6*w + 27*((w+1)*m) + r*(65*((w+1)*m) + 17*m + 126) := by
  change DistinctRows.ticks r m w + secondTicks r = _
  rw [DistinctRows.ticks_formula, secondTicks_eq]
  ring

theorem ticks_le (r m w : ℕ) : ticks r m w ≤ (r+1)*rate m w := by
  change DistinctRows.ticks r m w + secondTicks r ≤ _
  rw [secondTicks_eq, rate, Nat.mul_add, Nat.mul_comm (r+1) 31]
  have := DistinctRows.ticks_le r m w
  omega

/-- The bit cost of a linear number of visits at a polynomial rate.
Here A is the address size and b allows extra bits for large payload words. -/
def bitCost (r m w b A perRow : ℕ) :=
  (1 + 3*A + Nat.pow (DistinctRows.wordBound m w b A + 1) 2) * ((r+1)*perRow)

theorem charge_le {perRow : ℕ} (lay : Layout W B src dst r m)
    (sized : W.width ≤ max (DistinctRows.width r m w) b)
    (bound : q ≤ (r+1)*perRow) (L : ℕ) :
    W.unit L * q ≤ bitCost r m w b (addrBits (max W.hi L)) perRow := by
  apply Nat.mul_le_mul _ bound
  unfold Window.unit LinftySVP.Layered.price
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right
    (DistinctRows.env_width lay.rows sized L) 1) 2) _

/-- Execution from an arbitrary live caller PC. The prefix clauses range
over the actual run length, including the return tick and both loop exits. -/
theorem dedupPayload_placed (lay : Layout W B src dst r m)
    (input : Input B src dst w X Y t.mem) (fit : FitsTable w X)
    (hw : DistinctRows.width r m w ≤ W.width) (wide : FitsTable (W.env 0).width Y)
    (live : t.halted = false) (code : AtPC P t.pc (program t.pc)) (limit : t.pc+281 ≤ L) :
    let n := (chosen w X).length
    ∃ u k, DistinctRows.Placed W L dedupPayload P t u k (ticksFor r m w n)
        (writes B dst r m n) ∧
      u.pc = t.pc+281 ∧ Result t.mem B src dst w X Y u.mem ∧
      (∀ j ≤ k, ∀ y ∈ (execute P j t).support,
        Preserved B src dst r m n t.mem y.mem ∧ y.mem 213 = t.mem 213) ∧
      k ≤ (r+1)*rate m w ∧ u.time ≤ t.time + W.unit L * ((r+1)*rate m w) := by
  have len := DistinctRows.chosen_length w X
  have bound := (ticksFor_le len).trans (ticks_le r m w)
  obtain ⟨u, k, path, post⟩ := DistinctRows.place_run
    (dedupPayload_run_precise lay input fit hw wide) live code limit
  exact ⟨u, k, path, path.pc, post,
    fun j hj y hy => supplied_frame lay len (path.prefixFrame j hj y hy),
    path.bound.trans bound,
    path.charge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

/-- Raw memory with the usual window choice. In particular b can be zero
for payloads fitting in the address allowance. -/
theorem from_memory_placed (lay : Layout W B src dst r m) (args : Args t.mem B src dst r m w)
    (fit : Edge.RegionFits t.mem B.source (r*m) w)
    (wide : Edge.RegionFits t.mem src (r*2) (W.env 0).width)
    (sized : W.width = max (DistinctRows.width r m w) b)
    (live : t.halted = false) (code : AtPC P t.pc (program t.pc)) (limit : t.pc+281 ≤ L) :
    let A := addrBits (max W.hi L)
    let rows := Edge.tableView t.mem B.source r m
    let pairs := Edge.tableView t.mem src r 2
    let n := (chosen w rows).length
    ∃ u k, DistinctRows.Placed W L dedupPayload P t u k (ticksFor r m w n)
        (writes B dst r m n) ∧ u.pc = t.pc+281 ∧ Result t.mem B src dst w rows pairs u.mem ∧
      (∀ j ≤ k, ∀ y ∈ (execute P j t).support, Preserved B src dst r m n t.mem y.mem) ∧
      k ≤ (r+1)*rate m w ∧ (W.env L).width ≤ DistinctRows.wordBound m w b A ∧
      u.time ≤ t.time + bitCost r m w b A (rate m w) := by
  obtain ⟨u, k, path, pc, post, frame, bound, _⟩ := dedupPayload_placed lay
    ⟨args, fun _ _ => rfl, fun _ _ => rfl⟩ fit.rows ((le_max_left ..).trans sized.ge)
      wide.rows live code limit
  exact ⟨u, k, path, pc, post, fun j hj y hy => (frame j hj y hy).1, bound,
    DistinctRows.env_width lay.rows sized.le L,
    path.time.trans (Nat.add_le_add_left (charge_le lay sized.le bound L) _)⟩

#print axioms rate
#print axioms bitCost
#print axioms ticks_formula
#print axioms ticks_le
#print axioms charge_le
#print axioms dedupPayload_placed
#print axioms from_memory_placed

end CVPRelease.DedupPayload

