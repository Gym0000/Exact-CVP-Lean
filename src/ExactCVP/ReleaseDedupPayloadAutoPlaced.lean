import ExactCVP.ReleaseDedupPayloadAuto

/-! # Caller and cost interfaces for the self-sizing program -/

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
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Twice (Pair keepRows Cleared)

variable {u n : ℕ} {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h : Fin n → ℤ}
  {g : Pair n → Fin m → ℤ}
variable {P : Prog} {t : CPU} {L H b : ℕ}

/-- A sufficient window when pair IDs are bounded by the address limit. -/
def window (H r m w : ℕ) : Window := ⟨258, H, DistinctRows.width r m w, by decide⟩

theorem auto_placed (lay : Layout W B src dst r m)
    (input : AutoInput B src dst X Y t.mem)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width) (wide : FitsTable (W.env 0).width Y)
    (live : t.halted = false) (code : AtPC P t.pc (autoProgram t.pc)) (limit : t.pc+318 ≤ L) :
    let w := dataWidth X
    let n := (chosen w X).length
    ∃ y k, DistinctRows.Placed W L autoDedup P t y k (autoTicksFor r m w n)
        (autoWrites B dst r m n) ∧
      y.pc = t.pc+318 ∧ y.mem 213 = (w : ℤ) ∧ Result t.mem B src dst w X Y y.mem ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j t).support, Preserved B src dst r m n t.mem v.mem) ∧
      k ≤ (r+1)*autoRate m w ∧ y.time ≤ t.time + W.unit L * ((r+1)*autoRate m w) := by
  have len := DistinctRows.chosen_length (dataWidth X) X
  have bound := (autoTicksFor_le len).trans (autoTicks_le r m (dataWidth X))
  obtain ⟨y, k, path, post⟩ := DistinctRows.place_run
    (auto_run_precise lay input hw wide) live code limit
  exact ⟨y, k, path, path.pc, post.input.args.rows.pack.exponent, post,
    fun j hj v hv => preserved lay len (path.prefixFrame j hj v hv), path.bound.trans bound,
    path.charge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

/-- No row bound, exponent, or logical table is supplied at entry. The
width used in the cost expression is the actual maximum magnitude length. -/
theorem auto_from_memory_placed (lay : Layout W B src dst r m)
    (args : AutoArgs t.mem B src dst r m)
    (wide : Edge.RegionFits t.mem src (r*2) (W.env 0).width)
    (sized : W.width = max (DistinctRows.width r m (dataWidth (Edge.tableView t.mem B.source r m))) b)
    (live : t.halted = false) (code : AtPC P t.pc (autoProgram t.pc)) (limit : t.pc+318 ≤ L) :
    let A := addrBits (max W.hi L)
    let rows := Edge.tableView t.mem B.source r m
    let pairs := Edge.tableView t.mem src r 2
    let w := dataWidth rows
    let n := (chosen w rows).length
    ∃ y k, DistinctRows.Placed W L autoDedup P t y k (autoTicksFor r m w n)
        (autoWrites B dst r m n) ∧ y.pc = t.pc+318 ∧ y.mem 213 = (w : ℤ) ∧
      Result t.mem B src dst w rows pairs y.mem ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j t).support, Preserved B src dst r m n t.mem v.mem) ∧
      k ≤ (r+1)*autoRate m w ∧ (W.env L).width ≤ DistinctRows.wordBound m w b A ∧
      y.time ≤ t.time + bitCost r m w b A (autoRate m w) := by
  obtain ⟨y, k, path, pc, exponent, post, frame, bound, _⟩ := auto_placed lay
    (X := Edge.tableView t.mem B.source r m) ⟨args, fun _ _ => rfl, fun _ _ => rfl⟩
    ((le_max_left ..).trans sized.ge) wide.rows live code limit
  exact ⟨y, k, path, pc, exponent, post, frame, bound,
    DistinctRows.env_width lay.rows sized.le L,
    path.time.trans (Nat.add_le_add_left (charge_le lay sized.le bound L) _)⟩

/-- Per-group arrays with actual IDs in the caller's address range. The
cost polynomial has no dependence on the group size outside r+1 and
the address size. The same placement works for either projection. -/
theorem auto_group_placed (lay : Layout (window H r m (dataWidth X)) B src dst r m)
    (args : AutoArgs t.mem B src dst r m) (rows : TableAt t.mem B.source X)
    (pairs : IdsAt t.mem src ids) (hu : u ≤ H)
    (eq : ∀ i, X i = g (interpret A (ids i)))
    (live : t.halted = false) (code : AtPC P t.pc (autoProgram t.pc)) (limit : t.pc+318 ≤ L) :
    let w := dataWidth X
    let n := (chosen w X).length
    let W := window H r m w
    let a := addrBits (max H L)
    ∃ y k, DistinctRows.Placed W L autoDedup P t y k (autoTicksFor r m w n)
        (autoWrites B dst r m n) ∧
      y.pc = t.pc+318 ∧ y.mem 213 = (w : ℤ) ∧ GroupResult t.mem B src dst w A ids g X y.mem ∧
      (∀ j ≤ k, ∀ v ∈ (execute P j t).support, Preserved B src dst r m n t.mem v.mem) ∧
      k ≤ (r+1)*autoRate m w ∧ (W.env L).width ≤ w*m+m+w+2*a+2 ∧
      y.time ≤ t.time + bitCost r m w 0 a (autoRate m w) := by
  obtain ⟨y, k, path, pc, exponent, post, frame, bound, _⟩ := auto_placed lay
    ⟨args, rows, ids_table.mp pairs⟩ le_rfl (ids_address ids hu) live code limit
  have sized : (window H r m (dataWidth X)).width ≤ max (DistinctRows.width r m (dataWidth X)) 0 :=
    le_max_left ..
  exact ⟨y, k, path, pc, exponent, post.groupResult eq, frame, bound,
    DistinctRows.env_width lay.rows sized L,
    path.time.trans (Nat.add_le_add_left (charge_le lay sized bound L) _)⟩

theorem auto_group_run (lay : Layout W B src dst r m) (args : AutoArgs s B src dst r m)
    (rows : TableAt s B.source X) (pairs : IdsAt s src ids)
    (project : ∀ i, X i = g (interpret A (ids i)))
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width) (hu : u.size ≤ (W.env 0).width) :
    let w := dataWidth X
    Runs W autoDedup s (autoTicksFor r m w (chosen w X).length)
      (autoWrites B dst r m (chosen w X).length) (GroupResult s B src dst w A ids g X) := by
  apply (auto_run_precise lay ⟨args, rows, ids_table.mp pairs⟩ hw (ids_fit ids hu)).result
  exact fun _ _ res => res.groupResult project

theorem auto_W'_run (lay : Layout W B src dst r m) (args : AutoArgs s B src dst r m)
    (rows : TableAt s B.source (mids C A h ids)) (pairs : IdsAt s src ids)
    (hw : DistinctRows.width r m (dataWidth (mids C A h ids)) ≤ W.width)
    (hu : u.size ≤ (W.env 0).width) :
    let X := mids C A h ids
    let w := dataWidth X
    Runs W autoDedup s (autoTicksFor r m w (chosen w X).length)
      (autoWrites B dst r m (chosen w X).length) (GroupResult s B src dst w A ids (C.midRow h) X) :=
  auto_group_run lay args rows pairs (fun _ => rfl) hw hu

theorem auto_Z'_run (lay : Layout W B src dst r m) (args : AutoArgs s B src dst r m)
    (rows : TableAt s B.source (deltas C A ids)) (pairs : IdsAt s src ids)
    (hw : DistinctRows.width r m (dataWidth (deltas C A ids)) ≤ W.width)
    (hu : u.size ≤ (W.env 0).width) :
    let X := deltas C A ids
    let w := dataWidth X
    Runs W autoDedup s (autoTicksFor r m w (chosen w X).length)
      (autoWrites B dst r m (chosen w X).length) (GroupResult s B src dst w A ids C.diffRow X) :=
  auto_group_run lay args rows pairs (fun _ => rfl) hw hu

#print axioms window
#print axioms auto_placed
#print axioms auto_from_memory_placed
#print axioms auto_group_placed
#print axioms auto_group_run
#print axioms auto_W'_run
#print axioms auto_Z'_run

end CVPRelease.DedupPayload

