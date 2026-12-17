import ExactCVP.ReleaseDedupPayloadCounter

/-! # A closed entry that computes its own magnitude width -/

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

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

/-- One linear scan, one halving loop, one selection and two gathers. -/
def autoDedup : Text := .seq widthText dedupPayload
def autoProgram (pc : ℕ) : Prog := fragment ctl (lowered autoDedup) pc

theorem auto_clean : coinFree (lowered autoDedup) = true := rfl
theorem auto_size : (lowered autoDedup).size = 318 := rfl

theorem autoProgram_length (pc : ℕ) : (autoProgram pc).length = 318 := by
  rw [autoProgram, LinftySVP.Algorithm.Structured.fragment_length, auto_size]

def autoTicksFor (r m w k : ℕ) := widthTicks r m w + ticksFor r m w k
def autoTicks (r m w : ℕ) := autoTicksFor r m w r
def autoRate (m w : ℕ) := rate m w + (12 + 16*m + 7*w)

theorem widthTicks_eq (r m w : ℕ) : widthTicks r m w = 12 + 16*(r*m) + 7*w := by
  unfold widthTicks scanTicks
  ring

theorem autoTicks_formula (r m w : ℕ) :
    autoTicks r m w = 83 + 13*w + 27*((w+1)*m) + r*(65*((w+1)*m) + 33*m + 126) := by
  change widthTicks r m w + ticks r m w = _
  rw [widthTicks_eq, ticks_formula]
  ring

theorem autoTicks_le (r m w : ℕ) : autoTicks r m w ≤ (r+1)*autoRate m w := by
  change widthTicks r m w + ticks r m w ≤ _
  rw [autoRate, Nat.mul_add, Nat.add_comm (widthTicks ..)]
  apply Nat.add_le_add (ticks_le ..)
  rw [widthTicks_eq, Nat.add_mul, one_mul, Nat.mul_add, Nat.mul_add,
    Nat.mul_left_comm r 16 m]
  omega

theorem autoTicksFor_le (len : k ≤ r) : autoTicksFor r m w k ≤ autoTicks r m w :=
  Nat.add_le_add_left (ticksFor_le len) _

/-- The low-only width stage did not initialize or change the position tail. -/
theorem Result.before (res : Result v B src dst w X Y z) (high : 256 < B.ids)
    (fr : SameOutside widthWrites s v) : Result s B src dst w X Y z := by
  have out := res.selected
  refine ⟨res.input, res.fit, ⟨out.args, out.flags, out.words, out.count, ?_⟩, res.rows, res.pairs⟩
  intro j hj hr
  exact (out.untouched j hj hr).trans (fr _ (by rw [mem_widthWrites]; omega))

/-- The postcondition includes the computed integer in 213 and both
materialized tables, even if the caller supplied no initial exponent. -/
theorem auto_run_precise (lay : Layout W B src dst r m)
    (input : AutoInput B src dst X Y s)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width) (wide : FitsTable (W.env 0).width Y) :
    let w := dataWidth X
    let n := (chosen w X).length
    Runs W autoDedup s (autoTicksFor r m w n) (autoWrites B dst r m n)
      (Result s B src dst w X Y) := by
  let w := dataWidth X
  have body : Runs W autoDedup s (autoTicksFor r m w (chosen w X).length)
      (widthWrites ∪ writes B dst r m (chosen w X).length) (Result s B src dst w X Y) := by
    apply (width_run lay input hw).seq
    intro v fr ready
    apply (dedupPayload_run_precise lay ready (dataWidth_fits X) hw wide).result
    exact fun _ _ res => res.before lay.rows.sort.output.high fr
  exact body.mono width_sub le_rfl (fun _ _ h => h)

theorem auto_run (lay : Layout W B src dst r m) (input : AutoInput B src dst X Y s)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width) (wide : FitsTable (W.env 0).width Y) :
    Runs W autoDedup s (autoTicks r m (dataWidth X)) (autoWrites B dst r m r)
      (Result s B src dst (dataWidth X) X Y) := by
  have len := DistinctRows.chosen_length (dataWidth X) X
  exact (auto_run_precise lay input hw wide).mono (Finset.insert_subset_insert 213 (writes_sub len))
    (autoTicksFor_le len) (fun _ _ h => h)

theorem auto_from_memory (lay : Layout W B src dst r m) (args : AutoArgs s B src dst r m)
    (hw : DistinctRows.width r m (dataWidth (Edge.tableView s B.source r m)) ≤ W.width)
    (wide : Edge.RegionFits s src (r*2) (W.env 0).width) :
    let X := Edge.tableView s B.source r m
    let Y := Edge.tableView s src r 2
    Runs W autoDedup s (autoTicks r m (dataWidth X)) (autoWrites B dst r m r)
      (Result s B src dst (dataWidth X) X Y) :=
  auto_run lay ⟨args, fun _ _ => rfl, fun _ _ => rfl⟩ hw wide.rows

#print axioms auto_size
#print axioms widthTicks_eq
#print axioms autoTicksFor_le
#print axioms Result.before
#print axioms autoDedup
#print axioms autoProgram
#print axioms autoTicksFor
#print axioms autoTicks
#print axioms autoRate
#print axioms auto_clean
#print axioms autoProgram_length
#print axioms autoTicks_le
#print axioms auto_run_precise
#print axioms auto_run
#print axioms auto_from_memory

end CVPRelease.DedupPayload
