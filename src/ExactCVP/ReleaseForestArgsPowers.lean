import ExactCVP.ReleaseForestArgsShape

/-! Three exponent countdowns. Only their results enter the batch header arithmetic. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound)

variable {x : Args} {W : Window} {m : Mem}

theorem Room.four (r : Room x W) : bits (4*(x.w : ℤ)) ≤ (W.env 0).width := by
  have := x.w_le
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    r.cast (k := 4*x.w) (by unfold Args.scale; omega)

theorem arrival_block (r : Room x W) (v : x.Valid) (a : Ready x m) :
    Exact W (block arrivalOps) m 2 powerWrites (fun u => u 20 = x.arrivalExp) := by
  have hi := r.hi
  have hd := v.2
  have sub : x.d ≤ x.l := by omega
  have wd : addressBits x.d ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wl : addressBits x.l ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have ws : bits ((x.l : ℤ)-x.d) ≤ (W.env 0).width := by
    rw [← Nat.cast_sub sub]
    exact r.cast (by unfold Args.scale; omega)
  apply Exact.block arrivalOps
  · simp [arrivalOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.current, a.depth, a.four, wd, wl, ws, r.four]
    omega
  · simp [arrivalOps, writesIn, Named.Op.lower, opWrite, powerWrites, Setup.loopWrites]
  · simp [arrivalOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.current,
      a.depth, a.four, Args.arrivalExp, Nat.cast_sub sub]

theorem cap_block (r : Room x W) (a : Ready x m) (p : m 21 = x.arrivals) :
    Exact W (block capOps) m 5 powerWrites
      (fun u => u 103 = x.arrivals ∧ u 20 = x.capExp) := by
  have hi := r.hi
  have wz : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have wc : bits 19 ≤ (W.env 0).width := r.literal (k := 19) (by decide)
  have wp : addressBits x.arrivals ≤ (W.env 0).width :=
    x.arrivals_bits.trans (r.small (by omega))
  have wd : addressBits x.d ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wa : addressBits x.a ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wm : bits (19*(x.d:ℤ)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      r.cast (k := 19*x.d) (by unfold Args.scale; omega)
  have ws : bits ((x.a:ℤ)+19*x.d) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      r.cast (k := x.a+19*x.d) (by unfold Args.scale; omega)
  apply Exact.block capOps
  · simp [capOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.exponent, a.depth, a.four, a.zero, p,
      wz, wc, wp, wd, wa, wm, ws, r.four]
    omega
  · simp [capOps, writesIn, Named.Op.lower, opWrite, powerWrites, Setup.loopWrites]
  · simp [capOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.exponent,
      a.depth, a.four, a.zero, p, Args.capExp]

theorem save_block (r : Room x W) (a : Ready x m) (p : m 21 = x.cap) :
    Exact W (block saveOps) m 2 {20,116} (fun u => u 116 = x.cap ∧ u 20 = x.w) := by
  have hi := r.hi
  have hw := x.w_le
  have wz : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have wp : addressBits x.cap ≤ (W.env 0).width := x.cap_bits.trans (r.small (by omega))
  have ww : addressBits x.w ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  apply Exact.block saveOps
  · simp [saveOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.pad, a.zero, p, wz, wp, ww]
    omega
  · simp [saveOps, writesIn, Named.Op.lower, opWrite]
  · simp [saveOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.pad, a.zero, p]

theorem Ready.power_frame {u : Mem} (a : Ready x m) (fr : SameOutside powerWrites m u) :
    Ready x u :=
  a.frame fr (by simp [powerWrites, Setup.loopWrites]; intros; omega)

theorem power_exact (r : Room x W) (v : x.Valid) (a : Ready x m) :
    Exact W powerText m (powerTicks x) powerWrites (Powers x) := by
  have sub : Setup.loopWrites ⊆ powerWrites := Finset.subset_union_left
  have wa := x.arrival_bound.trans (r.small (by omega))
  have wc := x.cap_bound.trans (r.small (by omega))
  have ww := r.small (k := x.w+1) (by have := x.w_le; unfold Args.scale; omega)
  apply (arrival_block r v a).seq
  intro s fs hs
  apply (pow_exact r.hi wa hs).follow sub
  intro t ft ht
  have atT := a.power_frame (fs.trans (ft.mono sub))
  apply (cap_block r atT ht.1).seq
  rintro u fu ⟨records, exp⟩
  apply (pow_exact r.hi wc exp).follow sub
  intro z fz hz
  have atZ := atT.power_frame (fu.trans (fz.mono sub))
  apply (save_block r atZ hz.1).follow (by decide)
  rintro y fy ⟨limit, pad⟩
  apply (pow_exact r.hi ww pad).lift sub
  rintro q fq ⟨factor, ctrl⟩
  exact ⟨(fq 103 (by decide)).trans ((fy 103 (by decide)).trans
    ((fz 103 (by decide)).trans records)), (fq 116 (by decide)).trans limit, factor, ctrl⟩

end CVPRelease.ForestArgs
