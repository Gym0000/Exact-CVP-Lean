import ExactCVP.ReleaseRouteKeysRAMFixture

/-! # Boundary checks on concrete dirty entry memories -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open CVP CVP.BinaryFiber CVP.IntegerAveraging

open LinftySVP.Algorithm renaming State → CPU, Program → Image, Instr → Opcode,
  run → execute, step → machineStep, instructionCost → tariff
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

namespace Tests

/-- The first two rows differ only in the raw side. The last row changes
the first coefficient and the route label. The matrix's first entry is one. -/
def signed (j : ℕ) := exampleTable 1 1 j 3
  (fun i k => if k.val = 0 then (if i.val = 2 then -1 else -2)
              else if k.val = 15 then 3 else 0)
  (fun r _ => if r.val = 0 then 1 else 0)
  (fun i => if i.val = 0 then 4 else if i.val = 1 then 5 else 0)

theorem signed_small (j : ℕ) : Small (signed j) := by
  constructor <;> simp [signed,exampleTable,Table.n]

/-- Root parity of -2 is zero even though the shear would give -5. -/
theorem root : Check (signed 0) [11453246123,11453246123,3937053355] [0,1,0] 35 1484 := by
  apply check (signed_small 0) <;> decide

/-- The positive-depth numerator -5 has Euclidean residue 3 modulo 4. -/
theorem first : Check (signed 1) [829345913522469,829345913522469,160842843834661]
    [0,1,0] 51 2828 := by
  apply check (signed_small 1) <;> decide

/-- No exceptional prefix, with a different clock from level one. -/
theorem fullTurn : Check (signed 3) [829345913522469,829345913522469,160842843834661]
    [0,1,0] 51 2885 := by
  apply check (signed_small 3) <;> decide

/-- The exceptional first coordinate now has divisor eight. -/
theorem wrapped : Check (signed 4)
    [50190516167218071689,50190516167218071689,14449949524405815433]
    [0,1,0] 67 2996 := by
  apply check (signed_small 4) <;> decide

def empty := exampleTable 1 1 1 0 (fun i => Fin.elim0 i) (fun _ _ => 1) (fun i => Fin.elim0 i)

/-- Empty table with a nonempty matrix. Initialization and both exits are charged. -/
theorem noRows : Check empty [] [] 48 320 := by
  apply check (by constructor <;> decide) <;> decide

def noCoords := exampleTable 0 0 0 3 (fun _ i => Fin.elim0 i) (fun i => Fin.elim0 i)
  (fun i => if i.val = 2 then 2^80+1 else i.val)

/-- The multiplier is one, so the merged column consists entirely of labels. -/
theorem zeroDim : Check noCoords [0,0,2^79] [0,1,1] 81 830 := by
  apply check (by constructor <;> decide) <;> decide

def noCols := exampleTable 1 0 3 2 (fun _ _ => -1) (fun _ k => Fin.elim0 k) (fun _ => 0)

/-- Equal zero paths never update the maximum. Every packed digit is seven. -/
theorem zeroColumns : Check noCols [2^45-1,2^45-1] [0,0] 45 1596 := by
  apply check (by constructor <;> decide) <;> decide

private theorem oneKey (w : ℕ) (x : Vec 1) (fit : Edge.Fits w x) (val : x 0 = 1) :
    (RouteWord.merge w 1 x : ℤ) = 2^w+1 := by
  have step := PackRows.accum_step w x 0
  change PackRows.accum w x 1 = PackRows.accum w x 0 * _ + _ at step
  rw [RouteWord.merge,show RouteWord.label 1 = 0 from rfl,Nat.mul_zero,Nat.add_zero,
    PackRows.key,step,show PackRows.accum w x 0 = 0 from rfl,Nat.zero_mul,Nat.zero_add,
    (PackRows.digit_spec (fit 0)).1,val,PackRows.scale_eq,Nat.cast_pow,Nat.cast_ofNat,add_comm]

def longShift := exampleTable 0 1 2100 1 (fun _ _ => -7) (fun i => Fin.elim0 i) (fun _ => 1)

/-- b = 702 exceeds the address ceiling of 675. The exponent is a data
word. The singleton suffix still takes unsheared parity. -/
theorem largeExponent : (window longShift).hi < longShift.b ∧
    Check longShift [2^701+1] [1] 703 9407 := by
  refine ⟨by decide,?_⟩
  apply check (by constructor <;> decide)
  · change [(longShift.key ⟨0,by decide⟩ : ℤ)] = _
    let i : Fin longShift.u := ⟨0,by decide⟩
    have val : longShift.vector i ⟨0,by decide⟩ = 1 := by decide
    exact congrArg (fun z : ℤ => [z]) (oneKey longShift.w (longShift.vector i)
      (longShift.fits i) val)
  · decide
  · decide
  · decide

theorem dirty :
    image (signed 1) 20 = sentinel ∧ image (signed 1) 66 = sentinel ∧
    image (signed 1) 210 = sentinel ∧ image (signed 1) 256 = sentinel ∧
    image (signed 1) 490 = sentinel ∧ image (signed 1) 520 = sentinel ∧
    image (signed 1) 540 = sentinel ∧ image (signed 1) 119 = sentinel := by
  simp only [image,Finsupp.onFinset_apply]
  decide

def caller : Image := (List.replicate 7 .halt ++ code 7) ++ [.halt]

noncomputable def initial : CPU where
  mem := image (signed 1)
  pc := 7
  time := 19
  peak := LinftySVP.Algorithm.space (image (signed 1))
  halted := false

/-- The real caller returns at 202, immediately before its halt. -/
theorem placed :
    ∃ z, Placed (window (signed 1)) caller initial (signed 1) z ∧
      execute caller 2828 initial = PMF.pure z ∧ z.pc = 202 ∧ z.halted = false ∧
      z.mem 119 = sentinel ∧ z.mem 520 = 829345913522469 ∧ z.mem 541 = 1 := by
  have atPC : At caller 7 (code 7) := (LinftySVP.Algorithm.Structured.At.self caller).left.right
  have h := signed_small 1
  obtain ⟨z,r⟩ := table_placed (s := initial) h.layout h.input rfl atPC
  have saved := r.returned.frame _ (h.layout.bank (p := 119) (by decide) (by decide))
  have start : initial.mem 119 = sentinel := dirty.2.2.2.2.2.2.2
  have ticks : (signed 1).clock = 2828 := by decide
  refine ⟨z,r,ticks ▸ r.returned.span.run,r.execution.2.1,r.returned.live,saved.trans start,?_,?_⟩
  · exact (r.returned.value.keysAt ⟨0,by decide⟩).trans (by decide)
  · exact (r.returned.value.flagsAt ⟨1,by decide⟩).trans (by decide)

end Tests

end CVPRelease.RouteKeysRAM
