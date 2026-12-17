import ExactCVP.ReleaseRouteTapeCall

/-! # Boundary calls and a relocated two-record regression

All these tests invoke the charged machine theorems. The two-record case
starts with negative words in the scratch, control, mark and output cells.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem
open LinftySVP.Algorithm renaming Program → Prog, State → St, Instr → Ins, run → execute,
  instructionCost → charge

namespace Tests

variable {m : Mem} {q d e B p k : ℕ}

/-- No data, no destination condition, and just a failed outer test after setup. -/
theorem empty_list (src : 256 < q) (paths : 256 < d) (marks : 256 < e)
    (args : Args m q d e B p k 0) :
    Runs (listWindow q d e B p k 0) listText m 13 work (fun v =>
      v 20 = (q : ℤ) ∧ v 27 = 0 ∧ v 28 = (d : ℤ) ∧ v 29 = (e : ℤ) ∧
      ∀ x, 256 < x → v x = m x) := by
  have lay : Layout q d e (recordBits B p k) 0 :=
    ⟨src, paths, marks, by simp, by simp⟩
  let t : Bits (recordBits B p k * 0) := fun _ => false
  have tags : Resident m q t := by intro i; exact Fin.elim0 i
  have h := list_runs (fun _ => ()) lay list_room args tags
  rw [show listTicks p k 0 = 13 by simp [listTicks, loopTicks],
    show listWrites d e 0 = work by simp [listWrites, outputs]] at h
  apply h.result
  rintro v fr ⟨out, _⟩
  exact ⟨out.start, out.done, out.pathEnd, out.markEnd, fun x hx => fr x (by rw [mem_work]; omega)⟩

/-- The smallest path has one side and no group bits. The payload can
be empty, huge, or unrelated to the logical mark. -/
theorem side_only {b : Bool} (lo : 256 < q) (args : RecordArgs m q B 0 0)
    (side : m (q+B) = Pilot.B.tag b) :
    Runs (recordWindow q B 0 0) recordText m 20 recordWrites
      (fun v => RecordResult v q b.toNat) := by
  let t : Bits (recordBits B 0 0) := fun _ => b
  have tags : TaggedOn m q t (routeCells q B 0 0) := by
    intro i hi
    rw [cells_zero, mem_rg] at hi
    rw [show q+i.val = q+B by omega]
    exact side
  obtain ⟨v, h, result⟩ := record_exact (fun _ => ()) (W := recordWindow q B 0 0)
    lo le_rfl record_wide args tags
  apply h.toExactRun.runs
  change RecordResult v q (2*0 + b.toNat + 2*1*0) at result
  simpa using result

/-- A three-bit little-endian group 001 in numerical notation, followed by side one. -/
theorem root_only (lo : 256 < q) (args : RecordArgs m q 0 3 0)
    (tags : Resident m q (fun i : Fin 4 => decide (i.val = 0 ∨ i.val = 3))) :
    Runs (recordWindow q 0 3 0) recordText m 47 recordWrites
      (fun v => RecordResult v q 3) := by
  let t : Bits (recordBits 0 3 0) := fun i => decide (i.val = 0 ∨ i.val = 3)
  exact record_runs (fun _ => ()) (t := t) lo le_rfl record_wide args tags

/-- Four side-only digits include a zero root. No leading-bit convention
changes the number of transitions. -/
theorem side_path (lo : 256 < q) (args : RecordArgs m q 0 0 3)
    (tags : Resident m q (fun i : Fin 4 => decide (i.val = 1 ∨ i.val = 2))) :
    Runs (recordWindow q 0 0 3) recordText m 59 recordWrites
      (fun v => RecordResult v q 6) := by
  let t : Bits (recordBits 0 0 3) := fun i => decide (i.val = 1 ∨ i.val = 2)
  exact record_runs (fun _ => ()) (t := t) lo le_rfl record_wide args tags

/-- Two digits per record with the lower block written first. -/
def payload (i : ℕ) := decide (i ∈ [1,5,6,8,9,10,11,13])

def tape : Bits (recordBits 1 2 1 * 2) := fun i => payload i.val

private def cell (a : ℕ) : ℤ :=
  if a = 200 then 300 else if a = 201 then 1 else if a = 202 then 2
  else if a = 203 then 1 else if a = 204 then 2 else if a = 205 then 400
  else if a = 206 then 402 else if a = 300 ∨ a = 307 then -99
  else if 300 ≤ a ∧ a < 314 then Pilot.B.tag (payload (a-300)) else -77

noncomputable def memory : Mem :=
  Finsupp.onFinset (Finset.range 512) (fun a => if a < 512 then cell a else 0)
    (by intro a ha; simp only [Finset.mem_range]; by_contra hn; simp [hn] at ha)

theorem dirty :
    memory 20 = -77 ∧ memory 26 = -77 ∧ memory 256 = -77 ∧
    memory 300 = -99 ∧ memory 307 = -99 ∧
    memory 400 = -77 ∧ memory 401 = -77 ∧ memory 402 = -77 ∧ memory 403 = -77 := by
  simp only [memory, Finsupp.onFinset_apply]
  decide

theorem layout : Layout 300 400 402 (recordBits 1 2 1) 2 := by
  refine ⟨by decide, by decide, by decide, ?_, apart_disjoint (.inl (by decide))⟩
  exact Finset.disjoint_union_right.mpr
    ⟨apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide))⟩

theorem args : Args memory 300 400 402 1 2 1 2 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [memory, cell]

theorem tags : TaggedOn memory 300 tape (listCells 300 1 2 1 2) := by
  intro i hi
  simp only [listCells, routeCells, Finset.mem_union, mem_rg, Finset.notMem_empty,
    or_false, show recordBits 1 2 1 = 7 from rfl] at hi
  have bound : i.val < 14 := i.isLt
  rw [memory, Finsupp.onFinset_apply, ite_eq_left (by omega)]
  unfold cell
  split_ifs <;> try omega
  simp [tape]

def caller : Prog := (List.replicate 7 .halt ++ listProgram 7) ++ [.halt]

noncomputable def initial : St where
  mem := memory
  pc := 7
  time := 37
  peak := 0
  halted := false

/-- Real placement between unrelated instructions. The higher record
is emitted first. The two negative mark words survive all 167 ticks. -/
theorem chronological :
    ∃ z : St, execute caller 167 initial = PMF.pure z ∧ z.pc = 54 ∧ z.halted = false ∧
      z.mem 400 = 31 ∧ z.mem 401 = 42 ∧ z.mem 402 = 307 ∧ z.mem 403 = 300 ∧
      z.mem 300 = -99 ∧ z.mem 307 = -99 ∧
      Avoids caller initial 167 (markCells 300 1 2 1 2) ∧
      z.time ≤ 37 + listCost 300 400 402 1 2 1 2 caller.length := by
  have atEntry : At caller initial.pc (listProgram initial.pc) :=
    (LinftySVP.Algorithm.Structured.At.self caller).left.right
  obtain ⟨z, ret, out, avoid, _⟩ := list_call (s := initial) layout args tags rfl atEntry
  have result := out (fun _ => ())
  obtain ⟨first, high⟩ := result.get 0 (by decide)
  obtain ⟨second, low⟩ := result.get 1 (by decide)
  have c := ret.span.time
  rw [list_cost_eq] at c
  have frame := layout.preserve ret.frame
  have a := frame 300 (mem_rg.mpr ⟨by decide, by decide⟩)
  have b := frame 307 (mem_rg.mpr ⟨by decide, by decide⟩)
  exact ⟨z, ret.span.run, ret.pc, ret.live, first, second, high, low,
    a.trans dirty.2.2.2.1, b.trans dirty.2.2.2.2.1, avoid, c⟩

#print axioms empty_list
#print axioms side_only
#print axioms root_only
#print axioms side_path
#print axioms chronological

end Tests
end CVPRelease.RouteTape
