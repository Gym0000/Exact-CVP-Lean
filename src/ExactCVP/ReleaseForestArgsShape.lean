import ExactCVP.ReleaseForestArgsSetup

/-! The split, base pointer and inner depth. The index may also be zero. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound)

variable {x : Args} {W : Window} {m : Mem}

theorem product_bits {a b : ℤ} {i j : ℕ} (ha : bits a ≤ i) (hb : bits b ≤ j) :
    bits (a*b) ≤ i+j := (bits_mul_bound ..).trans (Nat.add_le_add ha hb)

theorem Room.cast (r : Room x W) {k : ℕ} (hk : k ≤ 32*x.scale) :
    bits (k : ℤ) ≤ (W.env 0).width := r.nat hk

theorem shape_block (r : Room x W) (v : x.Valid) (a : Ready x m) :
    Exact W (block shapeOps) m 5 shapeWrites
      (fun u => u 100 = x.d ∧ u 101 = x.tail ∧ u 118 = x.f) := by
  have hi := r.hi
  have w0 : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have w15 : bits 15 ≤ (W.env 0).width := r.literal (k := 15) (by decide)
  have wd : addressBits x.d ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wl : addressBits x.l ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wf : addressBits x.f ≤ (W.env 0).width := r.small (k := x.f.size)
    (by rw [x.scale_eq]; omega)
  have wp : bits (15*(x.d : ℤ)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      r.cast (k := 15*x.d) (by unfold Args.scale; omega)
  apply Exact.block shapeOps
  · simp [shapeOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.depth, a.current, a.zero, a.pointer,
      w0, w15, wd, wl, wf, wp]
    omega
  · simp [shapeOps, writesIn, Named.Op.lower, opWrite, shapeWrites]
  · simp [shapeOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.depth,
      a.current, a.zero, a.pointer, Args.tail, Nat.cast_sub v.2]

/-- A total natural predecessor using a single positive-divisor correction. -/
theorem corrected_index (v : x.Valid) :
    24*(x.ell : ℤ)*x.i + 1/((x.i : ℤ)+1) - 1 = (x.j : ℤ) := by
  by_cases zero : x.i = 0
  · simp [Args.j, Args.levels, zero]
  have hi : 0 < x.i := Nat.pos_of_ne_zero zero
  have e := x.levels_eq v hi
  have q : (1 : ℤ) / ((x.i : ℤ)+1) = 0 := Int.ediv_eq_zero_of_lt (by decide) (by omega)
  rw [q, add_zero]
  have h := congrArg (Nat.cast : ℕ → ℤ) e
  push_cast at h
  omega

theorem index_block (r : Room x W) (v : x.Valid) (a : Ready x m) :
    Exact W (block indexOps) m 7 {27,28,102} (fun u => u 102 = x.j) := by
  have hi := r.hi
  have he := x.ell_le
  have w1 : bits 1 ≤ (W.env 0).width := r.literal (k := 1) (by decide)
  have w24 : bits 24 ≤ (W.env 0).width := r.literal (k := 24) (by decide)
  have wl : addressBits x.ell ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wi : addressBits x.i ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have h1 := product_bits (show bits 24 ≤ 5 by decide)
    (show bits (x.ell : ℤ) ≤ x.ell from Setup.size_self _)
  have h2 := product_bits h1 (show bits (x.i : ℤ) ≤ x.i from Setup.size_self _)
  have hq : bits (1/((x.i : ℤ)+1)) ≤ 1 :=
    Nat.size_le_size (Int.natAbs_ediv_le_natAbs 1 _)
  have h3 := bits_add_bound _ _ h2 (hq.trans (by omega))
  have wp : bits ((x.i : ℤ)+1) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      r.cast (k := x.i+1) (by unfold Args.scale; omega)
  have wa := h1.trans (r.small (by unfold Args.scale; omega))
  have wb := h2.trans (r.small (by unfold Args.scale; omega))
  have wc := h3.trans (r.small (by unfold Args.scale; omega))
  have wq := hq.trans (r.small (by unfold Args.scale; omega))
  apply Exact.block indexOps
  · simp [indexOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.log, a.index, a.one, w1, w24, wl, wi, wp,
      wa, wb, wc, wq]
    omega
  · simp [indexOps, writesIn, Named.Op.lower, opWrite]
  · simpa [indexOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      a.log, a.index, a.one] using corrected_index v

theorem shape_exact (r : Room x W) (v : x.Valid) (a : Ready x m) :
    Exact W shapeText m 12 shapeWrites (Shape x) := by
  apply (shape_block r v a).seq (j := 7)
  rintro u fr ⟨d, tail, f⟩
  have a' := a.frame fr (by simp [shapeWrites]; intros; omega)
  apply (index_block r v a').lift (by decide)
  intro z last depth
  exact ⟨(last 100 (by decide)).trans d, (last 101 (by decide)).trans tail, depth,
    (last 118 (by decide)).trans f⟩

end CVPRelease.ForestArgs
