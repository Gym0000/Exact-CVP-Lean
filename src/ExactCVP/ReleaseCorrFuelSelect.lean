import ExactCVP.ReleaseCorrFuelRead

/-! # Consume the selected pair before reusing the grid descriptors -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (PairAt Regular)
variable {W : Window} {s : Memory} {m n p a i x y d b : ℕ} {A : Basis m n} {q : ℚ}

def readQuotient : Text :=
  .seq (block pick) (.seq Scalar.normCore (.seq (block saveRatio) (measure r[224] r[223])))

def selectText : Text :=
  .seq (.seq (.seq readQuotient commonText) (measure r[131] r[222])) (block finish)

def selectCode (pc : ℕ) := GridRAM.image selectText pc

theorem select_size : (lowered selectText).size = 105 := rfl
theorem select_clean : RSA.Machine.Primitives.coinFree (lowered selectText) = true := rfl

theorem select_regular : Regular selectText := by
  have a : Regular readQuotient := ⟨fun _ => rfl, rfl⟩
  have b : Regular commonText := ⟨fun _ => rfl, rfl⟩
  have c : Regular (measure r[131] r[222]) := ⟨fun _ => rfl, rfl⟩
  have f : Regular (block finish) := ⟨fun _ => rfl, rfl⟩
  exact ((a.seq b).seq c).seq f

theorem read_quotient_run (high : 257 < a) (top : a+2*i+1 < W.hi)
    (base : s 212 = (a:ℤ)) (index : s 135 = (i:ℤ)) (pair : PairAt s (a+2*i) (x,y))
    (cap : b+2 ≤ (W.env 0).width) (wx : x.size ≤ b) (wy : y.size ≤ b)
    (hy : 0 < y) (val : (x:ℚ)/y = q) :
    Runs W readQuotient s (quotientTicks b + 3) quotientWrites
      (fun u => Quotient q u ∧ q.num.natAbs.size ≤ b) := by
  have room : 256 < W.hi := by omega
  have wide : b ≤ (W.env 0).width := by omega
  have sub : bankWrites ⊆ quotientWrites :=
    Finset.Subset.trans (show bankWrites ⊆ reduceWrites from Finset.subset_union_left)
      Finset.subset_union_left
  have load := pick_run high top base index pair (wx.trans wide) (wy.trans wide)
  rw [show quotientTicks b + 3 = 6 + (22+12*b + (3+countTicks b)) by
    unfold quotientTicks reduceTicks; omega]
  refine (load.mono sub le_rfl (fun _ _ h => h)).seq_same ?_
  rintro u _ ⟨vx,vy⟩
  have norm := norm_run room wide vx vy wx wy hy val
  refine (norm.mono sub le_rfl (fun _ _ h => h)).seq_same ?_
  rintro v _ ⟨vn,vd,wn,wd⟩
  refine (save_run room vn vd (wn.trans wide) (wd.trans wide)).seq ?_
  intro r _ canon
  apply (measure_run r[224] r[223] room (by decide) (by omega) canon.num wn wide).result
  intro z fr length
  exact ⟨⟨⟨(fr 224 (by decide)).trans canon.num, (fr 225 (by decide)).trans canon.den⟩,
    length⟩,wn⟩

structure SelectArgs (m n p d i : ℕ) (s : Memory) : Prop extends Header m n p s where
  depth : s 131 = (d:ℤ)
  index : s 135 = (i:ℤ)

/-- This variant keeps the raw-input registers unchanged, even temporarily.
The first read depends on 212, which the product pass subsequently recycles. -/
theorem select_kernel (src : 257 < p) (endp : p+2+3*(m*n) ≤ W.hi)
    (high : 257 < a) (top : a+2*i+1 < W.hi)
    (budget : width m n (Grid.entryBits A) d.size b ≤ W.width)
    (args : SelectArgs m n p d i s) (data : WordsAt s p (Spec.basisFields A))
    (base : s 212 = (a:ℤ)) (pair : PairAt s (a+2*i) (x,y))
    (wx : x.size ≤ b) (wy : y.size ≤ b) (hy : 0 < y) (val : (x:ℚ)/y = q) :
    Runs W selectText s (ticks m n (Grid.entryBits A) d.size b + 3) writes (Result A d q) := by
  have room : 256 < W.hi := by omega
  have wide : W.width ≤ (W.env 0).width := by simp [Window.env]; omega
  unfold width at budget
  have pre : Runs W (.seq readQuotient commonText) s
      (quotientTicks b + 3 + commonTicks m n (Grid.entryBits A)) (quotientWrites ∪ commonWrites)
      (fun v => Common A v ∧ Quotient q v ∧ q.num.natAbs.size ≤ b) := by
    refine (read_quotient_run high top base args.index pair (by omega : b+2 ≤ (W.env 0).width)
      wx wy hy val).seq ?_
    rintro u fr ⟨r,fit⟩
    have head : Header m n p u :=
      ⟨(fr 120 (by rw [mem_quotient]; omega)).trans args.rows,
       (fr 121 (by rw [mem_quotient]; omega)).trans args.cols,
       (fr 130 (by rw [mem_quotient]; omega)).trans args.base⟩
    have keptData : WordsAt u p (Spec.basisFields A) :=
      fun j => (fr _ (by rw [mem_quotient]; omega)).trans (data j)
    apply (common_run src endp (by omega) head keptData).result
    intro v keep c
    exact ⟨c,⟨⟨(keep 224 (by rw [mem_common]; omega)).trans r.num,
      (keep 225 (by rw [mem_common]; omega)).trans r.den⟩,
      (keep 223 (by rw [mem_common]; omega)).trans r.length⟩,fit⟩
  rw [Finset.union_comm quotientWrites commonWrites,
    show quotientTicks b + 3 + commonTicks m n (Grid.entryBits A) =
      commonTicks m n (Grid.entryBits A) + quotientTicks b + 3 by omega] at pre
  have inputs : Runs W (.seq (.seq readQuotient commonText) (measure r[131] r[222])) s
      (sampleTicks m n (Grid.entryBits A) d.size b + 3) sampleWrites
      (fun u => Measures A d q u ∧ q.num.natAbs.size ≤ b) := by
    rw [sampleTicks, Nat.add_right_comm _ (countTicks d.size) 3]
    refine pre.seq ?_
    rintro v fr ⟨c,r,fit⟩
    have vd := (fr 131 (by rw [Finset.mem_union, mem_common, mem_quotient]; omega)).trans args.depth
    apply (measure_run r[131] r[222] room (by decide) (by omega) vd le_rfl (by omega)).result
    intro u keep depth
    exact ⟨⟨⟨(keep 220 (by decide)).trans c.product, (keep 221 (by decide)).trans c.length⟩,
      ⟨⟨(keep 224 (by decide)).trans r.num, (keep 225 (by decide)).trans r.den⟩,
       (keep 223 (by decide)).trans r.length⟩, depth⟩, fit⟩
  rw [ticks, Nat.add_right_comm _ 5 3]
  refine inputs.seq ?_
  rintro v _ ⟨h,fit⟩
  apply finish_run room h
  have := common_size A
  omega

#print axioms selectText
#print axioms selectCode
#print axioms select_regular
#print axioms select_kernel

end CVPRelease.CorrFuel
