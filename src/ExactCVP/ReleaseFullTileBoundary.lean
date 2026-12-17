import ExactCVP.ReleaseFullTileHandoff

/-! # Live executions from dirty scratch and signed output regions -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


namespace Boundary

noncomputable def start (limit pc : ℕ) (word : ℕ → ℤ) : State :=
  let mem : Memory := Finsupp.onFinset (Finset.range limit)
    (fun i => if i < limit then word i else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra h; simp [h] at hi)
  { init mem with pc := pc, time := 91, peak := 0 }

theorem clean (limit pc : ℕ) (word : ℕ → ℤ) : Guest.Clean limit (start limit pc word).mem := by
  intro i hi
  change (if i < limit then word i else 0) = 0
  exact ite_eq_right (by omega)

/-- The last X block contains just one real row, Y is full, and Z has
fewer rows than the side. The target begins immediately after Z. -/
def tables : Split.IntInput 3 2 1 2 :=
  ⟨![![7,5],![-4,2],![2,-1]], ![![1,3],![-3,-1]], ![![-2,4]],
    by decide,by decide,by decide⟩

def blockId : Split.BlockId 3 2 1 2 := (⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)
def loc : Locations := ⟨258,264,268,270⟩

def mixed (old : ℤ) (i : ℕ) : ℤ :=
  if i = 100 then 3 else if i = 101 then 2 else if i = 102 then 1 else
  if i = 103 then 2 else if i = 104 then 2 else if i = 105 then 1 else
  if i = 106 then 0 else if i = 107 then 0 else if i = 108 then 258 else
  if i = 109 then 264 else if i = 110 then 268 else if i = 111 then 270 else
  if i = 258 then 7 else if i = 259 then 5 else if i = 260 then -4 else
  if i = 261 then 2 else if i = 262 then 2 else if i = 263 then -1 else
  if i = 264 then 1 else if i = 265 then 3 else if i = 266 then -3 else
  if i = 267 then -1 else if i = 268 then -2 else if i = 269 then 4 else old

theorem mixed_input (old : ℤ) :
    Input loc 3 tables blockId (start 294 3 (mixed old)).mem := by
  refine ⟨by decide,by constructor <;> decide,?_,⟨by constructor <;> rfl,?_,?_,?_⟩,
    clean 294 3 _⟩
  · constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  all_goals intro i j; fin_cases i <;> fin_cases j <;> rfl

def host (Z : Program) : Program :=
  [.halt,.halt,.halt] ++ (code 3 ++ SignedRAM.code 235 Z) ++ [.halt]

/-- A nonzero PC and arbitrary old signed words. The next instruction
belongs to the solver and has not executed. -/
theorem partial_block (old : ℤ) (Z : Program) :
    let s := start 294 3 (mixed old)
    s.mem 20 = old ∧ s.mem 256 = old ∧ s.mem 270 = old ∧ s.mem 282 = old ∧ s.mem 293 = old ∧
    ∃ t, Return (host Z) s t loc 3 tables blockId ∧
      run (host Z) 787 s = PMF.pure t ∧ t.pc = 235 ∧ t.halted = false ∧ WellFormed t ∧
      Guest.Placed (host Z) t.pc (SignedRAM.code t.pc Z) ∧ t.mem 35 = old ∧
      t.mem 105 = 1 ∧ t.mem 258 = 7 ∧ t.mem 270 = 2 ∧ t.mem 273 = -1 ∧
      t.mem 274 = 1 ∧ t.mem 276 = -3 ∧ t.mem 278 = -2 ∧ t.mem 281 = 4 ∧
      t.mem 282 = 3 ∧ t.mem 285 = -5 ∧ t.mem 286 = 30 ∧ t.mem 289 = 14 ∧
      t.mem 290 = 4 ∧ t.mem 293 = 4 ∧ t.mem 210 = 2 ∧ t.mem 254 = 282 ∧
      t.mem 212 = 294 ∧ Guest.Clean 294 t.mem := by
  intro s
  have site : Guest.Placed (host Z) s.pc (code s.pc ++ SignedRAM.code (s.pc+232) Z) :=
    Dock.placed_between [.halt,.halt,.halt] (code 3 ++ SignedRAM.code 235 Z) [.halt]
  obtain ⟨t,r,pl,_,same⟩ := at_signed (mixed_input old) rfl site
  have a := r.result
  have p := a.padded
  have o := a.input.original
  have d := a.ptrs.dock
  obtain ⟨ab,bc,ca⟩ := a.resident.signed
  exact ⟨rfl,rfl,rfl,rfl,rfl,t,r,r.run_eq,r.next,r.live,r.well_peak.1,pl,same,
    o.regs.gx,o.xs 0 0,p.xs 0 0,p.xs 1 1,p.ys 0 0,p.ys 1 0,p.zs 0 0,p.zs 1 1,
    ab 0 0,ab 1 1,bc 0 0,bc 1 1,ca 0 0,ca 1 1,d.dim,d.srcPtr,d.basePtr,a.input.clean⟩

#print axioms partial_block

/-- Zero stride, side one, and a source length strictly above the end
of all storage. The three empty pads and the signed source coincide. -/
def blank : Split.IntInput 1000 1 1 0 :=
  ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,by decide,by decide,by decide⟩

def lastId : Split.BlockId 1000 1 1 1 := (⟨999,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)
def colocated : Locations := ⟨258,258,258,258⟩

def emptyWords (old : ℤ) (i : ℕ) : ℤ :=
  if i = 100 then 1000 else if i = 101 then 1 else if i = 102 then 1 else
  if i = 103 then 0 else if i = 104 then 1 else if i = 105 then 999 else
  if i = 106 then 0 else if i = 107 then 0 else
  if 108 ≤ i ∧ i ≤ 111 then 258 else old

theorem empty_input (old : ℤ) (pc : ℕ) :
    Input colocated 0 blank lastId (start 261 pc (emptyWords old)).mem := by
  refine ⟨by decide,by constructor <;> decide,?_,⟨by constructor <;> rfl,?_,?_,?_⟩,
    clean 261 pc _⟩
  · constructor <;> intro _ j <;> exact Fin.elim0 j
  all_goals intro _ j; exact Fin.elim0 j

theorem zero_stride (old : ℤ) (before after : Program) :
    let s := start 261 before.length (emptyWords old)
    let H := before ++ code before.length ++ after
    s.mem 258 = old ∧ s.mem 259 = old ∧ s.mem 260 = old ∧
    ∃ t, Return H s t colocated 0 blank lastId ∧ run H 184 s = PMF.pure t ∧
      H[t.pc]? = after[0]? ∧ t.mem 105 = 999 ∧ t.mem 210 = 1 ∧ t.mem 254 = 258 ∧
      t.mem 212 = 261 ∧ t.mem 258 = 0 ∧ t.mem 259 = 0 ∧ t.mem 260 = 0 ∧
      Guest.Clean 261 t.mem := by
  intro s H
  obtain ⟨t,r,next⟩ := embedded before after rfl (empty_input old before.length) rfl
  have a := r.result
  have reg := a.ptrs.dock
  obtain ⟨ab,bc,ca⟩ := a.resident.signed
  exact ⟨rfl,rfl,rfl,t,r,r.run_eq,next,a.input.original.regs.gx,reg.dim,reg.srcPtr,reg.basePtr,
    ab 0 0,bc 0 0,ca 0 0,a.input.clean⟩

#print axioms zero_stride
end Boundary

end CVPRelease.FullTile
