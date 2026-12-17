import ExactCVP.ReleaseTreeHeadBoundary

/-! # A positive cut and two different keys from the same dirty entry -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

namespace Boundary
open EndLeaf.Boundary (host host_at)
open scoped ENNReal

def left : Maps 15 1 := zeroMap 1 1
def right : Maps 15 1 := oneRow (d := 1) ⟨0,by decide⟩ 1
def args := packed (counters 2) mixed 258 (1*16+1)

theorem offsets :
    args.p = 293 ∧ (args.draw 1 1).square = 308 ∧ (args.draw 1 1).raw = 580 ∧
    (args.draw 1 1).next = 595 ∧ (Cached.bases args 1 1 1).free = 629 := by decide

private theorem field_pair (C : LevelReuse.Cache (15*1+1)) (M : Maps 15 1) (J : ℕ)
    (hk : 1 ≤ 15*1+1) {m : Memory} {base : ℕ}
    (words : WordsAt m base (LevelReuse.rows C M J hk)) :
    let v := LevelReuse.row C M J (Fin.castAdd 1 (0 : Fin 15)) (Fin.natAdd 15 (0 : Fin 1))
    m (base+32) = v.num ∧ m (base+33) = (v.den : ℤ) := by
  unfold LevelReuse.rows at words
  rw [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil] at words
  exact (CenterRAM.row_fields.mp words).2.2 (Fin.natAdd 15 (0 : Fin 1))

/-- Check the numerator and denominator of the last coefficient of
the single reverse row. At least one of these two RAM cells must change. -/
theorem different_words {u v : Memory} {base : ℕ}
    (one : WordsAt u base (keyed mixed right).base.leaf.problem.rows)
    (zero : WordsAt v base (keyed mixed left).base.leaf.problem.rows) :
    u (base+32) ≠ v (base+32) ∨ u (base+33) ≠ v (base+33) := by
  let C := LevelReuse.prepare mixed.A mixed.t
  let i : Fin 15 := ⟨0,by decide⟩
  let j : Fin 1 := 0
  let y := j.natAdd 15
  have full : LinearIndependent ℚ mixed.A.col := (unit_valid _).full
  have cells {M : Maps 15 1} {m : Memory}
      (words : WordsAt m base (keyed mixed M).base.leaf.problem.rows) :
      m (base+32) = (LevelReuse.row C M mixed.J (i.castAdd 1) y).num ∧
      m (base+33) = ((LevelReuse.row C M mixed.J (i.castAdd 1) y).den : ℤ) := by
    rw [← VarianceRAM.Waiting.rows_eq (keyed mixed M).base.leaf.problem full] at words
    exact field_pair C M mixed.J mixed.hk words
  obtain ⟨n,d⟩ := cells one
  obtain ⟨n',d'⟩ := cells zero
  by_contra! eq
  have pos := (LevelReuse.raw mixed.t full (i.castAdd 1)).2.2.1
  exact field_changes (d := 1) C i j mixed.J pos
    (Rat.ext (n.symm.trans (eq.1.trans n')) (Int.ofNat_inj.mp (d.symm.trans (eq.2.trans d'))))

theorem positive_cut (old : Memory) (pc clock peak : ℕ) (more : Program) :
    let P := host pc Cached.text more
    ∃ m, Entry args mixed m ∧ Cached.Chart args mixed m ∧
      m 580 = old 580 ∧ m 595 = old 595 ∧ m 629 = old 629 ∧
      let s := initial m pc clock peak
      ∃ ret lengths,
        FlagImage.Stage P s (Cached.stepBound args mixed + Cached.polynomial args mixed pc)
          (MatrixDraw.law 1 1) (Cached.outcome args mixed P s) (Cached.exits args mixed ret lengths) ∧
        (ret left).mem 580 = 0 ∧ (ret right).mem 580 = 1 ∧
        ((ret right).mem 627 ≠ (ret left).mem 627 ∨ (ret right).mem 628 ≠ (ret left).mem 628) ∧
        ∀ M, (ret M).pc = pc+308 ∧ (ret M).mem 100 = 2 ∧ (ret M).mem 113 = 595 ∧
          (ret M).mem 163 = 580 ∧ (ret M).mem 218 = 308 ∧ (ret M).mem 228 = 595 ∧
          (ret M).mem 227 = 629 ∧ (ret M).mem 629 = old 629 ∧
          (Cached.batch args mixed M pc).Valid ∧ (Cached.batch args mixed M pc).Input (ret M).mem ∧
          (Cached.exits args mixed ret lengths).map (fun x => read 1 1 x.state) M =
            ((2 : ℝ≥0∞)^15)⁻¹ := by
  intro P
  obtain ⟨m,h,data,fr⟩ := Cached.packed_input (counters 2) mixed old (b := 258)
    (by decide) (unit_valid _)
  have dirty (i : ℕ) (hi : 293 ≤ i) : m i = old i :=
    fr i (by rw [mem_registers]; omega) (.inr (offsets.1.trans_le hi))
  refine ⟨m,h,data,dirty _ (by decide),dirty _ (by decide),dirty _ (by decide),?_⟩
  intro s
  obtain ⟨_,_,_,_,_,ret,lengths,e,stage,_,checks⟩ :=
    Cached.spec (s := s) (P := P) (a := args) h data rfl (host_at pc Cached.text more)
  obtain ⟨_,square,raw,next,free⟩ := offsets
  have read0 (M : Maps 15 1) : (ret M).mem 580 = ((M 0 0).val : ℤ) := by
    have word := (e.post M).resident.raw (0 : Fin 15) (0 : Fin 1)
    rw [raw] at word
    exact word
  have rows (M : Maps 15 1) :
      WordsAt (ret M).mem 595 (keyed mixed M).base.leaf.problem.rows := by
    rw [← next]
    exact (e.post M).ports.arrays.rows
  refine ⟨ret,lengths,stage,read0 left,read0 right,different_words (rows right) (rows left),
    fun M => ?_⟩
  have z := e.post M
  have keep : (ret M).mem 629 = s.mem 629 := by
    apply e.frame M
    have hp := offsets.1
    simp only [Cached.writes,Cached.restWrites,Finset.mem_union,mem_save,mem_wire,
      Cached.mem_setup,LeafPorts.mem_writes,MatrixDraw.mem_writes,Cached.rowWrites,
      ShearRAM.batchWrites,ShearRAM.mem_footprint,ShearRAM.rowLen,next]
    change ¬ (_ ∨ (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (_ ∧ 629 < 595)) ∨ _)
    omega
  exact ⟨z.pc,z.input.count,z.resident.pointers.free.trans (congrArg Nat.cast next),
    z.rawPtr.trans (congrArg Nat.cast raw),z.input.leaf.matPtr.trans (congrArg Nat.cast square),
    z.ports.regs.rows.trans (congrArg Nat.cast next),z.ports.regs.free.trans (congrArg Nat.cast free),
    keep.trans (dirty _ (by decide)),z.valid,z.input,(checks M).2.2.2⟩

#print axioms different_words
#print axioms positive_cut
end Boundary
end CVPRelease.TreeHead
