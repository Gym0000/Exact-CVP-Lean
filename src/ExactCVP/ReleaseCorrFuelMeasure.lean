import ExactCVP.ReleaseCorrFuelProduct

/-! # Three physical bit counters and a canonical quotient -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory} {b x y : ℕ} {q : ℚ}

def copy (a c : Fin 256) : Ops := [.const r[22] 0, .add c a r[22]]

theorem copy_run (a c : Fin 256) (room : 256 < W.hi) (ne : a.val ≠ 22)
    (v : s a.val = (x : ℤ)) (fit : x.size ≤ (W.env 0).width) :
    Runs W (block (copy a c)) s 2 {22,c.val} (fun u => u c.val = (x : ℤ)) := by
  have wx : addressBits x ≤ (W.env 0).width := fit
  refine Runs.block (copy a c) ?_ ?_ ?_
  · simp [copy, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ne, v, wx, show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [copy, writesIn, Named.Op.lower, writeAddress]
  · simp [copy, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ne, v]

/-- Count by repeated halving, including the zero-input exit test.
The source is copied first so the original word need not be consumed. -/
def measure (a c : Fin 256) : Text :=
  .seq (block (copy a r[20])) (.seq Setup.sizeText (block (copy r[21] c)))

def countTicks (b : ℕ) := 2 + (1 + (b*7 + 3) + 2)

theorem measure_run (a c : Fin 256) (room : 256 < W.hi) (ne : a.val ≠ 22)
    (large : 2 ≤ (W.env 0).width) (val : s a.val = (x : ℤ))
    (fit : x.size ≤ b) (wide : b ≤ (W.env 0).width) :
    Runs W (measure a c) s (countTicks b) (bankWrites ∪ {c.val})
      (fun u => u c.val = (x.size : ℤ)) := by
  have wx := fit.trans wide
  have h := (copy_run a r[20] room ne val wx).seq fun _ _ top =>
    (Setup.size_run room large wx top).seq fun _ _ sz =>
      copy_run r[21] c room (by decide) sz ((Setup.size_self x.size).trans wx)
  apply h.mono _ (by unfold countTicks; omega) (fun _ _ result => result)
  intro i hi
  simp only [Setup.loopWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_bank] at hi ⊢
  omega

def loadRatio : Ops :=
  [.const r[22] 0, .add r[20] r[132] r[22], .add r[21] r[133] r[22]]

def saveRatio : Ops :=
  [.const r[22] 0, .add r[224] r[20] r[22], .add r[225] r[21] r[22]]

def reduceText : Text := .seq (block loadRatio) (.seq Scalar.normCore (block saveRatio))
def reduceTicks (b : ℕ) := 3 + (22 + 12*b + 3)
def reduceWrites : Finset ℕ := bankWrites ∪ {224,225}

structure Reduced (q : ℚ) (u : Memory) : Prop where
  num : u 224 = (q.num.natAbs : ℤ)
  den : u 225 = (q.den : ℤ)

theorem load_run (room : 256 < W.hi) (num : s 132 = (x : ℤ)) (den : s 133 = (y : ℤ))
    (wx : x.size ≤ (W.env 0).width) (wy : y.size ≤ (W.env 0).width) :
    Runs W (block loadRatio) s 3 bankWrites (fun u => u 20 = (x : ℤ) ∧ u 21 = (y : ℤ)) := by
  change addressBits x ≤ _ at wx
  change addressBits y ≤ _ at wy
  refine Runs.block loadRatio ?_ ?_ ?_
  · simp [loadRatio, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, num, den, wx, wy, show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [loadRatio, writesIn, Named.Op.lower, writeAddress, mem_bank]
  · simp [loadRatio, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, num, den]

theorem save_run (room : 256 < W.hi) (num : s 20 = (q.num.natAbs : ℤ))
    (den : s 21 = (q.den : ℤ)) (wx : q.num.natAbs.size ≤ (W.env 0).width)
    (wy : q.den.size ≤ (W.env 0).width) :
    Runs W (block saveRatio) s 3 reduceWrites (Reduced q) := by
  have wx : bits |q.num| ≤ (W.env 0).width := by
    simpa using (show bits (q.num.natAbs : ℤ) ≤ (W.env 0).width from wx)
  change addressBits q.den ≤ _ at wy
  refine Runs.block saveRatio ?_ ?_ ?_
  · simp [saveRatio, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, num, den, wx, wy, show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [saveRatio, writesIn, Named.Op.lower, writeAddress, reduceWrites, mem_bank]
  · constructor <;> simp [saveRatio, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, num, den]

theorem reduce_run (room : 256 < W.hi) (wide : b ≤ (W.env 0).width)
    (num : s 132 = (x : ℤ)) (den : s 133 = (y : ℤ))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y)
    (val : (x : ℚ) / y = q) :
    Runs W reduceText s (reduceTicks b) reduceWrites
      (fun u => Reduced q u ∧ q.num.natAbs.size ≤ b) := by
  have sub : bankWrites ⊆ reduceWrites := Finset.subset_union_left
  have load := load_run room num den (wx.trans wide) (wy.trans wide)
  refine (load.mono sub le_rfl (fun _ _ h => h)).seq_same ?_
  rintro u _ ⟨vx,vy⟩
  have path := norm_run room wide vx vy wx wy hy val
  refine (path.mono sub le_rfl (fun _ _ h => h)).seq_same ?_
  rintro v _ ⟨vn,vd,wn,wd⟩
  exact (save_run room vn vd (wn.trans wide) (wd.trans wide)).result (fun _ _ h => ⟨h,wn⟩)

#print axioms measure
#print axioms reduceText
#print axioms measure_run
#print axioms reduce_run

end CVPRelease.CorrFuel
