import ExactCVP.ReleaseTreeHeadSpec

/-! # Concrete dirty-memory and relocation checks at the consumer boundary -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

namespace Boundary
open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host host_at)
open scoped ENNReal

def counters (marks : ℕ) : Args := ⟨0,marks,0,73,11,259,3,0,0,0,0⟩

def empty : Request 0 0 0 0 := {LeafBatch.Boundary.rankZero with J := 1}

def initial (m : Memory) (pc clock peak : ℕ) : State :=
  {init m with pc := pc, time := clock, peak := peak}

theorem empty_valid : Valid (counters 0) empty := by
  refine ⟨rfl,?_,(LeafBatch.Boundary.zero_valid 0 0).positive,by decide⟩
  let : IsEmpty (Fin (15*0+0)) := ⟨fun i => Fin.elim0 i⟩
  exact linearIndependent_empty_type

theorem empty_mass : LeafPorts.mass empty = 32 := LeafPorts.Boundary.rank_zero_mass

theorem empty_count : empty.reader.count = 15 := by
  rw [LeafPorts.count_eq,empty_mass,zero_mul,add_zero]
  change (1^3+2) * Nat.clog 2 32 = 15
  decide

/-- The smallest allowed frontier, a single empty child, no marks and
no coin instructions. The setup still fetches and measures a positive sum. -/
theorem at_minimum (old : Memory) (pc clock peak : ℕ) (more : Program) :
    let x := packed (counters 0) empty 258 0
    let P := host pc text more
    ∃ m, Entry x empty m ∧ m 20 = old 20 ∧ m 163 = old 163 ∧ m 265 = old 265 ∧
      let s := initial m pc clock peak
      ∃ z, run P 145 s = PMF.pure z ∧ z.pc = pc+165 ∧ z.halted = false ∧
        z.mem 100 = 0 ∧ z.mem 163 = 265 ∧ z.mem 201 = 15 ∧ z.mem 204 = 32 ∧
        z.mem 218 = 265 ∧ z.mem 219 = 280 ∧ z.mem 265 = old 265 ∧
        (batch x empty empty.M pc).Input z.mem := by
  intro x P
  obtain ⟨m,h,rows,fr⟩ := packed_input (counters 0) empty old (b := 258) (by decide)
    empty_valid (.inl rfl)
  have dirty : m 265 = old 265 := fr _ (by rw [mem_registers]; decide) (.inr le_rfl)
  refine ⟨m,h,fr _ (by rw [mem_registers]; decide) (.inl (by decide)),
    fr _ (by rw [mem_registers]; decide) (.inl (by decide)),dirty,?_⟩
  intro s
  obtain ⟨_,_,_,ret,e⟩ := execute (s := s) (P := P) (a := x) h rows rfl (host_at pc text more)
  have ticksEq : ticks x empty = 145 := by
    rw [ticks,empty_mass,MatrixDraw.ticks_eq,show LeafPorts.ticks 32 = 64 by decide]
    norm_num [x,packed,counters,Args.draw,MatrixDraw.Params.n,MatrixDraw.Params.cells,
      MatrixDraw.Params.area,MatrixDraw.Params.rows]
  have constant : (MatrixDraw.law 0 0).map ret = PMF.pure (ret empty.M) := by
    have same : ret = fun _ => ret empty.M := by
      funext M
      exact congrArg ret (funext fun i => Fin.elim0 i)
    calc
      _ = (MatrixDraw.law 0 0).map (fun _ => ret empty.M) := congrArg (PMF.map · _) same
      _ = _ := PMF.map_const ..
  have z := e.delivery empty.M
  have len : (ret empty.M).mem 201 = (empty.reader.count : ℤ) := z.input.leaf.draw.len
  have dst : (ret empty.M).mem 219 = ((265+empty.reader.count+0 : ℕ) : ℤ) := z.ports_read.2.2.1
  rw [empty_count] at len dst
  have total : (ret empty.M).mem 204 = (LeafPorts.mass empty : ℤ) := (e.post empty.M).output.mass
  rw [empty_mass] at total
  have same : (ret empty.M).mem 265 = s.mem 265 := by
    apply z.frame
    simp only [writes,Finset.mem_union,mem_save,mem_wire,LeafPorts.mem_writes,MatrixDraw.mem_writes]
    change ¬ (_ ∨ (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (265 ≤ 265 ∧ 265 < 265)) ∨ _)
    omega
  exact ⟨_,ticksEq ▸ e.physical.trans constant,z.pc,z.live,z.input.count,z.rawPtr,len,total,
    z.input.leaf.matPtr,dst,same.trans dirty,z.input⟩

def unitReader (c : ℕ) (cut : c ≤ 16) : Request 1 1 16 c :=
  reader 1 cut (fun _ => 0) 1 1 0 0 [fun _ => -3] (by simp)

theorem unit_valid {c : ℕ} (cut : c ≤ 16) : Valid (counters 2) (unitReader c cut) := by
  refine ⟨rfl,?_,show (0:ℚ) < 1 from zero_lt_one,show 0 < 1 from Nat.zero_lt_one⟩
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  change (1 : Matrix (Fin 16) (Fin 16) ℚ).det ≠ 0
  rw [Matrix.det_one]
  exact one_ne_zero

def flat := unitReader 0 (by decide)
def mixed := unitReader 1 (by decide)

theorem flat_mass : LeafPorts.mass flat = 32 := by
  have pos := flat.base.variance_pos (unit_valid (by decide : 0 ≤ 16)).positive
  have lim := IntegerTable.total_bounds (RationalReader.score flat.A flat.t flat.xs.get)
    flat.pos flat.base.variance 5 pos
  exact Nat.le_antisymm lim.2 lim.1

/-- A genuine fifteen-bit uniform draw with two marks and zero cut.
The last raw bit is read through the saved pointer. -/
theorem rectangular (old : Memory) (pc clock peak : ℕ) (more : Program) :
    let x := packed (counters 2) flat 258 0
    let P := host pc text more
    ∃ m, Entry x flat m ∧ m 562 = old 562 ∧
      let s := initial m pc clock peak
      ∃ ret : Maps 15 1 → State, run P 2586 s = (MatrixDraw.law 1 1).map ret ∧
        ∀ M, (ret M).pc = pc+165 ∧ (ret M).mem 100 = 2 ∧ (ret M).mem 163 = 562 ∧
          (ret M).mem 165 = 11 ∧ (ret M).mem 166 = 259 ∧ (ret M).mem 167 = 3 ∧
          (ret M).mem 218 = 290 ∧ (ret M).mem 227 = 577 ∧
          (ret M).mem 576 = ((M 14 0).val : ℤ) ∧ (batch x flat M pc).Valid ∧
          (batch x flat M pc).Input (ret M).mem ∧
          (run P 2586 s).map (read 1 1) M = ((2 : ℝ≥0∞)^15)⁻¹ := by
  intro x P
  obtain ⟨m,h,rows,fr⟩ := packed_input (counters 2) flat old (b := 258) (by decide)
    (unit_valid _) (.inl rfl)
  refine ⟨m,h,fr _ (by rw [mem_registers]; decide) (.inr (by decide)),?_⟩
  intro s
  obtain ⟨_,_,_,ret,e⟩ := execute (s := s) (P := P) (a := x) h rows rfl (host_at pc text more)
  have ticksEq : ticks x flat = 2586 := by
    rw [ticks,flat_mass,MatrixDraw.ticks_eq,show LeafPorts.ticks 32 = 64 by decide]
    norm_num [x,packed,counters,Args.draw,MatrixDraw.Params.n,MatrixDraw.Params.cells,
      MatrixDraw.Params.area,MatrixDraw.Params.rows]
  rw [← ticksEq]
  refine ⟨ret,e.physical,fun M => ?_⟩
  have z := e.post M
  have hp : x.p = 275 := by unfold x; decide
  have raw : (x.draw 1 1).raw = 562 := by simp only [Args.draw,hp]; decide
  have mat : (x.draw 1 1).square = 290 := by simp only [Args.draw,hp]; decide
  have next : (x.draw 1 1).next = 577 := by simp only [Args.draw,hp]; decide
  refine ⟨z.pc,z.input.count,z.rawPtr.trans (congrArg Nat.cast raw),z.saved.used,z.saved.concat,
    z.saved.remaining,z.input.leaf.matPtr.trans (congrArg Nat.cast mat),
    z.ports.regs.free.trans (congrArg Nat.cast next),?_,z.valid,z.input,e.probability M⟩
  have last : (ret M).mem ((x.draw 1 1).raw+14*1+0) = ((M 14 0).val : ℤ) := z.resident.raw (14 : Fin 15) (0 : Fin 1)
  rw [raw] at last
  exact last

theorem mixed_needs_rows (a : Args) (m : Memory) : ¬ ReadyRows a mixed m :=
  fun h => h.no_mix (unit_valid _).full (by decide) (by decide) (by decide)

#print axioms at_minimum
#print axioms rectangular
#print axioms mixed_needs_rows

end Boundary
end CVPRelease.TreeHead
