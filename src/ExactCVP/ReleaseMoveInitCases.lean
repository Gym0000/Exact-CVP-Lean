import ExactCVP.ReleaseMoveInitBoundary

/-! # Positive rank examples on actual supported returns -/

namespace CVPRelease.MoveInit.Boundary

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At)
open CVPRelease.Flow (Exit)
open scoped Matrix

variable {d : ℕ} {P : Program} {s : State}

/-- A 16-bit offset of all ones selects 131071. The next 17 ones
represent exactly 131071 and exhaust the single attempt. -/
def saturated : NetTape.Tape 1 0 := fun _ => true

/-- Offset zero selects 65536, followed by a 16-bit value of two. -/
def evenPivot : NetTape.Tape 1 0 := fun i => i.val == 30

/-- Both two-bit bins are three, which is out of range at height two. -/
def badBins : NetTape.Tape 1 2 := fun _ => true

private theorem out_of_range {n H m : ℕ} (a : ResidueRAM.Tape n H)
    (large : m^n ≤ ResidueRAM.raw m a) :
    Residue.accepted n m 1 (Residue.prefixBits (Residue.bitCount n m 1) a) = none := by
  apply (Residue.accepted_none_iff _).mpr
  intro i
  obtain rfl : i = Weights.Pure.first := Subsingleton.elim ..
  exact large

private theorem zero_formula (A : Spec.Basis d 1) (a : NetTape.Tape 1 0) :
    NetTape.prepare A 0 a = NetTape.forModulus A 0 0 (NetFront.modulus a)
      (NetFront.residueBlock a) (NetFront.signedBlock a) := by
  obtain ⟨hu,hv⟩ := NetFront.zero_bins a
  rw [NetTape.prepare, NetTape.atBins]
  change (if NetFront.u a ≤ 0 ∧ NetFront.v a ≤ 0 then
    NetTape.forModulus A 0 (NetFront.v a) (NetFront.modulus a)
      (NetFront.residueBlock a) (NetFront.signedBlock a) else .padding) = _
  rw [ite_eq_left ⟨hu.le,hv.le⟩,hv]

theorem saturation :
    ResidueRAM.raw 131071 (NetFront.residueBlock saturated) = 131071 := by
  have len : ResidueRAM.width 1 131071 = 17 := by
    rw [ResidueRAM.width_eq _ (by decide)]
    decide
  unfold ResidueRAM.raw ResidueRAM.sample
  rw [len]
  decide

theorem exhausted_plan (A : Spec.Basis d 1) :
    NetTape.prepare A 0 saturated = .ask ⟨A,1,-1⟩ := by
  have modulus : NetFront.modulus saturated = 131071 := by decide
  rw [zero_formula,modulus]
  have exhausted := out_of_range (m := 131071) (NetFront.residueBlock saturated)
    (by rw [saturation,pow_one])
  exact NetTape.exhausted (s := NetFront.signedBlock saturated) A (by decide) 0 exhausted

theorem nonunit_plan (A : Spec.Basis d 1) :
    NetTape.prepare A 0 evenPivot = .rejected := rfl

theorem padding_plan (A : Spec.Basis d 1) :
    NetTape.prepare A 2 badBins = .padding := rfl

/-- Two supported exits of the very same placed program on the same input.
One stores the identity and transmits A, the other suppresses the call. -/
theorem active_cases (A : Spec.Basis d 1) (e : Entry s.mem 258 1 0)
    (live : s.halted = false) (atCode : At P s.pc (code s.pc)) :
    ∃ μ, DrawRun P s 258 A 0 μ ∧
      (∃ y ∈ μ.support, y.value = saturated ∧ y.state ∈ (run P y.ticks s).support ∧
        y.state.mem 225 = 292 ∧ y.state.mem 226 = 293 ∧ y.state.mem 228 = 294 ∧
        y.state.mem 220 = 1 ∧ y.state.mem 227 = 1 ∧ y.state.mem 222 = -1 ∧
        y.state.mem 293 = 1 ∧ readPlan A y.state.mem = .ask ⟨A,1,-1⟩) ∧
      (∃ y ∈ μ.support, y.value = evenPivot ∧ y.state ∈ (run P y.ticks s).support ∧
        y.state.mem 220 = 1 ∧ y.state.mem 227 = 0 ∧ readPlan A y.state.mem = .rejected) := by
  obtain ⟨μ,g⟩ := physical A (by decide) e live atCode
  refine ⟨μ,g,?_,?_⟩
  · obtain ⟨y,hy,bits,supported,out⟩ := g.reaches saturated
    have h := g.paths y hy
    have saved := h.stored.1
    rw [exhausted_plan] at out
    obtain ⟨good,flag,sign,matrix,_⟩ := out
    refine ⟨y,hy,bits,supported,saved.res,saved.matrix,saved.frontier,good,flag,sign,?_,?_⟩
    · have cell := matrix 0 0
      change y.state.mem 293 = (1 : Forced.IntMatrix 1) 0 0 at cell
      simpa using cell
    · rw [h.read,bits,exhausted_plan]
  · obtain ⟨y,hy,bits,supported,out⟩ := g.reaches evenPivot
    rw [nonunit_plan] at out
    exact ⟨y,hy,bits,supported,out.1,out.2,by rw [(g.paths y hy).read,bits,nonunit_plan]⟩

/-- The padding exit retains both destination descriptors and the frontier. -/
theorem padded_case (A : Spec.Basis d 1) (e : Entry s.mem 258 1 2)
    (live : s.halted = false) (atCode : At P s.pc (code s.pc)) :
    ∃ y : Exit (NetTape.Tape 1 2), y.value = badBins ∧ y.state ∈ (run P y.ticks s).support ∧
      y.state.pc = s.pc+336 ∧ y.state.mem 225 = 302 ∧ y.state.mem 226 = 303 ∧
      y.state.mem 228 = 304 ∧ y.state.mem 220 = 0 ∧ y.state.mem 227 = 0 ∧
      readPlan A y.state.mem = .padding := by
  obtain ⟨_,g⟩ := physical A (by decide) e live atCode
  obtain ⟨y,hy,bits,supported,out⟩ := g.reaches badBins
  have h := g.paths y hy
  have saved := h.stored.1
  rw [padding_plan] at out
  exact ⟨y,bits,supported,h.result.1,saved.res,saved.matrix,saved.frontier,out.1,out.2,
    by rw [h.read,bits,padding_plan]⟩

/-- A one-bit increase in the height encoding at eight adds seven loop
ticks and seven tape cells when the rank is three. -/
theorem crossover (old : LinftySVP.Algorithm.Memory) (A : Spec.Basis d 3) :
    let B := link (List.replicate 4095 .halt) [.halt]
    (∃ s z, s.pc = 4095 ∧ s.mem 211 = 7 ∧ Site B s z 258 3 7 ∧
      run B 40 s = PMF.pure z ∧ z.pc = 4120 ∧ z.mem 21 = 3 ∧ z.mem 23 = 72 ∧
      z.mem 201 = 109 ∧ z.mem 225 = 367 ∧ z.mem 226 = 370 ∧ z.mem 228 = 379) ∧
    (∃ s z, s.pc = 4095 ∧ s.mem 211 = 8 ∧ Site B s z 258 3 8 ∧
      run B 47 s = PMF.pure z ∧ z.pc = 4120 ∧ z.mem 21 = 4 ∧ z.mem 23 = 75 ∧
      z.mem 201 = 116 ∧ z.mem 225 = 374 ∧ z.mem 226 = 377 ∧ z.mem 228 = 386) := by
  intro B
  constructor
  · obtain ⟨s,z,_,pc,_,_,_,g,_⟩ :=
      fixture old (List.replicate 4095 .halt) [.halt] A 258 7 5 0 (by decide)
    rw [List.length_replicate] at pc
    have f := g.init.result
    exact ⟨s,z,pc,g.init.entry.height,g,g.init.toPlaced.returned,by rw [g.init.pc,size,pc],
      f.bin,f.budget,f.tape.len,f.res,f.matrix,f.frontier⟩
  · obtain ⟨s,z,_,pc,_,_,_,g,_⟩ :=
      fixture old (List.replicate 4095 .halt) [.halt] A 258 8 5 0 (by decide)
    rw [List.length_replicate] at pc
    have f := g.init.result
    exact ⟨s,z,pc,g.init.entry.height,g,g.init.toPlaced.returned,by rw [g.init.pc,size,pc],
      f.bin,f.budget,f.tape.len,f.res,f.matrix,f.frontier⟩

#print axioms saturated
#print axioms evenPivot
#print axioms badBins
#print axioms exhausted_plan
#print axioms nonunit_plan
#print axioms active_cases
#print axioms padded_case
#print axioms crossover
end CVPRelease.MoveInit.Boundary
