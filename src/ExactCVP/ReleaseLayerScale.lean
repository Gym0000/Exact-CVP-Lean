import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseWeightFrame
import ExactCVP.ReleaseSpineRise

/-!
# Reusing the actual level index for weights and for the scalar chart

The old numerator and denominator are not assumed to be reduced, or
even positive separately. Multiplying them first preserves the positive
quotient when the two input words are both negative. The target of the
parent record at 177 and 178 stays untouched.
-/
namespace CVPRelease.LayerScale
open LinftySVP.Algorithm (Memory Program State bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Algorithm.Structured.Op (writeAddress eval instruction)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open ForestArgs (Args Shape Input Ready Exact setupText shapeText setupTicks powTicks)
open PickScan (Fraction)
open FlagImage (Local)

def levels : Ops :=
  [.const r[20] 24,.mul r[20] r[20] r[24],.mul r[20] r[20] r[144]]

def pair : Ops :=
  [.mul r[56] r[171] r[172],.mul r[57] r[172] r[172],.mul r[56] r[56] r[21]]

def text : Text := .seq setupText (.seq shapeText (.seq (block levels)
  (.seq Setup.powText (block pair))))

def program (pc : ℕ) := fragment ctl (lowered text) pc

def writes := ForestArgs.setupWrites ∪ (ForestArgs.shapeWrites ∪
  (({20} : Finset ℕ) ∪ (Setup.loopWrites ∪ {56,57})))

def bitsFor (x : Args) (p : Fraction) :=
  x.width+x.levels + 2*(bits p.num + bits p.den) + 2

def window (x : Args) (p : Fraction) : Window := ⟨258,258,bitsFor x p,by decide⟩
def ticks (x : Args) := setupTicks x + (12 + (3 + (powTicks x.levels+3)))
def price (x : Args) (p : Fraction) (pc : ℕ) :=
  (window x p).unit (pc+(lowered text).size) * ticks x

variable {x : Args} {p : Fraction} {s z : State} {u v : Memory} {P : Program} {i : ℕ}

theorem length (pc : ℕ) : (program pc).length = 47 := by
  rw [program,LinftySVP.Algorithm.Structured.fragment_length];rfl

theorem mem_writes : i ∈ writes ↔ (20 ≤ i ∧ i ≤ 28) ∨ i = 56 ∨ i = 57 ∨
    (100 ≤ i ∧ i ≤ 102) ∨ i = 117 ∨ i = 118 ∨ i = 256 := by
  simp only [writes,ForestArgs.setupWrites,ForestArgs.shapeWrites,Setup.loopWrites,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg]
  omega

theorem cover (x : Args) (p : Fraction) : bitsFor x p ≤ ((window x p).env 0).width :=
  (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem room (x : Args) (p : Fraction) : ForestArgs.Room x (window x p) :=
  ⟨by change 256 < 258;decide,le_trans (by unfold bitsFor;omega) (cover x p)⟩

theorem exponent (h : Ready x u) (p : Fraction) :
    Exact (window x p) (block levels) u 3 {20} (fun v => v 20 = (x.levels:ℤ)) := by
  have r := room x p
  have := x.ell_le
  have w24 : bits 24 ≤ ((window x p).env 0).width := r.literal (k := 24) (by decide)
  have wl : addressBits x.ell ≤ ((window x p).env 0).width := r.nat (by unfold Args.scale;omega)
  have wi : addressBits x.i ≤ ((window x p).env 0).width := r.nat (by unfold Args.scale;omega)
  have z := ForestArgs.product_bits (show bits 24 ≤ 5 by decide)
    (show bits (x.ell:ℤ) ≤ x.ell from Setup.size_self _)
  have wp := z.trans (r.small (by unfold Args.scale;omega))
  apply Exact.block levels
  · simp [levels,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,h.log,h.index,wl,wi,wp,w24]
    simp [window]
  · simp [levels,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  · simp [levels,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
      Finsupp.update_apply,h.log,h.index,Args.levels]

def Value (x : Args) (p : Fraction) (v : Memory) :=
  v 56 = (SpineRise.target p x.n x.i).num ∧ v 57 = (SpineRise.target p x.n x.i).den

theorem multiply (num : u 171 = p.num) (den : u 172 = p.den)
    (pow : u 21 = ((2^x.levels:ℕ):ℤ)) :
    Exact (window x p) (block pair) u 3 {56,57} (Value x p) := by
  have width := cover x p
  unfold bitsFor at width
  have w₁ : bits p.num ≤ ((window x p).env 0).width := by omega
  have w₂ : bits p.den ≤ ((window x p).env 0).width := by omega
  have w₃ := (LinftySVP.Algorithm.bits_mul_bound p.num p.den).trans
    (show bits p.num+bits p.den ≤ ((window x p).env 0).width by omega)
  have w₄ : bits (2^x.levels:ℤ) ≤ ((window x p).env 0).width := by
    have aux : (2^x.levels:ℕ).size ≤ ((window x p).env 0).width := by rw [Nat.size_pow]; omega
    simpa using (show bits ((2^x.levels:ℕ):ℤ) ≤ ((window x p).env 0).width from aux)
  apply Exact.block pair
  · simp [pair,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,num,den,pow,w₁,w₂,w₃,w₄]
    simp [window]
  · simp [pair,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress]
  · simp [Value,pair,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,eval,
      Finsupp.update_apply,num,den,pow,SpineRise.target,SpineRise.power_eq,SpineRise.depth,
      Args.levels,Args.ell]

theorem exact_run (valid : x.Valid) (h : Input x u)
    (num : u 171 = p.num) (den : u 172 = p.den) :
    Exact (window x p) text u (ticks x) writes (fun v => Shape x v ∧ Value x p v) := by
  have r := room x p
  apply (ForestArgs.setup_exact r valid h).join
  intro a fa headed
  apply (ForestArgs.shape_exact r valid headed).join
  intro b fb shape
  have ready := headed.frame fb (by simp [ForestArgs.shapeWrites];intros;omega)
  apply (exponent ready p).join
  intro v fv cnt
  have enough : x.levels+1 ≤ ((window x p).env 0).width :=
    le_trans (by unfold bitsFor;omega) (cover x p)
  apply (ForestArgs.pow_exact r.hi enough cnt).join
  intro y fy pow
  have all := ((fa.union_trans fb).union_trans fv).union_trans fy
  have mul := multiply ((all 171 (by decide)).trans num) ((all 172 (by decide)).trans den) pow.1
  apply mul.lift (Finset.Subset.refl _)
  intro z fz result
  have fr := (fv.union_trans fy).union_trans fz
  exact ⟨⟨(fr 100 (by decide)).trans shape.split,(fr 101 (by decide)).trans shape.suffix,
    (fr 102 (by decide)).trans shape.inner,(fr 118 (by decide)).trans shape.base⟩,result⟩

#print axioms program
#print axioms exact_run
end CVPRelease.LayerScale
