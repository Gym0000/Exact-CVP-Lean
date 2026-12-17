import ExactCVP.ReleaseResidueRAMWidths

/-! Minimality of the physical write set. A write counts even when the
new value happens to equal the old one. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.WordRAM.Compiler
open GaussRAM (Aligned relocate PriceTrace)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

variable {q : ℕ → LinftySVP.Algorithm.State} {ops : ℕ → LinftySVP.Algorithm.Instr}

/- For each direct destination, mark a set of relative PCs containing
the entry but excluding the return. Every edge leaving that set writes
the destination. The two ways of setting 203 have different exit edges.
Cell 256 is always set on the way to the final loop exit jump at 51 or the back edge at 58. -/
private def pending (a i : ℕ) : Bool :=
  Nat.blt i 59 &&
  (if a = 256 then !(Nat.beq i 51 || Nat.beq i 58)
   else if a = 203 then Nat.ble i 42 || Nat.beq i 45
   else Nat.ble i (if a = 20 then 11 else if a = 21 then 12 else
        if a = 22 then 0 else if a = 23 then 2 else if a = 24 then 40 else
        if a = 200 then 23 else if a = 201 then 24 else 3))

private def directTarget (a : ℕ) : LinftySVP.Algorithm.Instr → Bool
  | .const r _ | .add r .. | .sub r .. | .mul r .. | .ediv r .. | .emod r ..
  | .load r _ | .randBit r => Nat.beq r a
  | .jmpPos .. | .halt | .store .. => false

private def jumpsInside (a : ℕ) : LinftySVP.Algorithm.Instr → Bool
  | .jmpPos _ target => pending a target
  | _ => true

private def checkEdge (a i : ℕ) (op : LinftySVP.Algorithm.Instr) : Bool :=
  !pending a i || directTarget a op || (pending a (i+1) && jumpsInside a op)

private def covered (a : ℕ) : Bool :=
  pending a 0 && (List.range 59).all fun i =>
    match image[i]? with
    | some op => checkEdge a i op
    | none => false

private theorem covered_scratch {a : ℕ} (mem : a ∈ scratch) : covered a = true := by
  rw [mem_scratch] at mem
  rcases mem with rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · decide
  · interval_cases a <;> decide
  · interval_cases a <;> decide

private theorem edge {a base : ℕ} {op : LinftySVP.Algorithm.Instr}
    (h : checkEdge a i op = true) (inside : pending a i = true)
    (pc : v.pc = base + i)
    (miss : writeTarget v.mem (relocate base op) ≠ some a) :
    ∃ l, pending a l = true ∧
      (LinftySVP.Algorithm.deterministicState v (relocate base op)).pc = base + l := by
  have notHit : directTarget a op ≠ true := by
    intro hit
    apply miss
    cases op <;> simp only [directTarget, Nat.beq_eq, Bool.false_eq_true] at hit <;>
      exact congrArg some hit
  simp only [checkEdge, inside, Bool.not_true, Bool.false_or, notHit,
    Bool.and_eq_true] at h
  have fall : v.pc+1 = base+(i+1) := by rw [pc]; rfl
  cases op with
  | jmpPos r target =>
    change ∃ l, pending a l = true ∧
      (if 0 < v.mem r then base+target else v.pc+1) = base+l
    split
    · exact ⟨target, h.2, rfl⟩
    · exact ⟨i+1, h.1, fall⟩
  | halt => exact ⟨i, inside, pc⟩
  | _ => exact ⟨i+1, h.1, fall⟩

namespace Execution

variable (f : Execution w P s z p src dst x)
    (tr : Trace P s z (ticks p x) w.hi (dataWidth w) q ops)
include f tr

private theorem scratch_hit {a : ℕ} (ha : a ∈ scratch) :
    ∃ j < ticks p x, writeTarget (q j).mem (ops j) = some a := by
  have cov := covered_scratch ha
  rw [covered, Bool.and_eq_true, List.all_eq_true] at cov
  have code : At P s.pc (image.map (relocate s.pc)) := by
    unfold image
    rw [← GaussRAM.fragment_shift, Nat.add_zero]
    exact f.atPC
  by_contra! miss
  have stay (j : ℕ) (hj : j ≤ ticks p x) :
      ∃ i, pending a i = true ∧ (q j).pc = s.pc + i := by
    induction j with
    | zero => exact ⟨0, cov.1, by rw [tr.start, Nat.add_zero]⟩
    | succ j ih =>
      obtain ⟨i, before, pc⟩ := ih (by omega)
      have lt : i < 59 := by
        have test := (Bool.and_eq_true _ _).mp before |>.1
        exact Nat.blt_eq.mp test
      have check := cov.2 i (List.mem_range.mpr lt)
      have entry := tr.fetch j hj
      rw [pc, code i (by rw [List.length_map]; exact lt), List.getElem?_map] at entry
      cases g : image[i]? with
      | none => rw [g] at entry; cases entry
      | some op =>
        rw [g] at entry check
        have val : ops j = relocate s.pc op := (Option.some.inj entry).symm
        rw [tr.next j hj, val]
        exact edge (op := op) check before pc (by rw [← val]; exact miss j hj)
  obtain ⟨i, before, pc⟩ := stay _ le_rfl
  rw [tr.finish, f.pc, text_size] at pc
  have eq := Nat.add_left_cancel pc
  rw [← eq] at before
  cases before

end Execution

namespace Execution

variable (f : Execution w P s z p src dst x)
include f

/-- The actual set of write targets is exactly the claimed frame at every
placement. This includes repeated stores of zeros to cells already zero. -/
theorem exact_writes (tr : Trace P s z (ticks p x) w.hi (dataWidth w) q ops) (a : ℕ) :
    a ∈ writes dst n ↔ ∃ j < ticks p x, writeTarget (q j).mem (ops j) = some a := by
  constructor
  · rw [writes, Finset.mem_union, mem_rg]
    rintro (ha | ⟨lo, hi⟩)
    · exact f.scratch_hit tr ha
    · let i : Fin n := ⟨a-dst, by omega⟩
      have hj := storeTick_lt p x i
      have stores := f.stores tr
      have op := (stores.exactTimes _ hj 21 24).mpr ⟨rfl, rfl, i, rfl⟩
      refine ⟨_, hj, ?_⟩
      rw [op, writeTarget, (stores.values i).1, Int.toNat_natCast]
      exact congrArg some (Nat.add_sub_of_le lo)
  · rintro ⟨j, hj, hit⟩
    exact f.toPlaced.trace.writes j hj (q j) (tr.toPriceTrace.support hj.le)
      (tr.paid j hj).1 (ops j) (tr.fetch j hj) a hit

theorem prefix_iff (E : Finset ℕ) :
    PrefixIn residueText s.mem (ticks p x) E ↔ writes dst n ⊆ E := by
  constructor
  · intro pre a ha
    obtain ⟨q, ops, tr⟩ := f.priced
    obtain ⟨j, hj, hit⟩ := (f.exact_writes tr a).mp ha
    exact pre P s rfl f.start f.atPC j hj (q j) (tr.toPriceTrace.support hj.le)
      (tr.paid j hj).1 (ops j) (tr.fetch j hj) a hit
  · intro sub
    exact (Lookup.widenPath f.path sub).prefixIn

end Execution

#print axioms Execution.exact_writes
#print axioms Execution.prefix_iff

end CVPRelease.ResidueRAM
