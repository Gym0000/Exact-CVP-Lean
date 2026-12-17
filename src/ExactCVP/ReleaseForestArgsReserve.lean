import ExactCVP.ReleaseForestArgsPowers

/-! Select the repetition count and advance the frontier without traversing the interval. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound)

variable {x : Args} {W : Window} {m : Mem}

def originalPart (x : Args) := (1-x.aux.toNat)*x.original

theorem originalPart_le (x : Args) : originalPart x ≤ x.original := by
  unfold originalPart
  exact (Nat.mul_le_mul_right _ (Nat.sub_le 1 _)).trans_eq (one_mul _)

theorem Room.mode (r : Room x W) : addressBits x.aux.toNat ≤ (W.env 0).width :=
  r.nat ((mode_le x).trans (by unfold Args.scale; omega))

theorem original_block (r : Room x W) (a : Ready x m) :
    Exact W (block originalOps) m 7 finishWrites (fun u => u 27 = originalPart x) := by
  have hi := r.hi
  have w1 : bits 1 ≤ (W.env 0).width := r.literal (k := 1) (by decide)
  have w2 : bits 2 ≤ (W.env 0).width := r.literal (k := 2) (by decide)
  have w32 : bits 32 ≤ (W.env 0).width := r.literal (k := 32) (by decide)
  have wn : addressBits x.n ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wb : addressBits x.b ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wc : bits ((x.b:ℤ)+2) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      r.cast (k := x.b+2) (by unfold Args.scale; omega)
  have ws : bits ((x.n:ℤ)+(x.b+2)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      r.cast (k := x.n+(x.b+2)) (by unfold Args.scale; omega)
  have wp : bits (32*((x.n:ℤ)+(x.b+2))) ≤ (W.env 0).width := by
    have h : bits (x.original : ℤ) ≤ (W.env 0).width := x.original_bits.trans (r.small (by omega))
    simpa [Args.original, ForestInput.count] using h
  have wm : bits (1-(x.aux.toNat:ℤ)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_sub (mode_le x), Nat.cast_one] using
      r.cast (k := 1-x.aux.toNat) (by unfold Args.scale; omega)
  apply Exact.block originalOps
  · simp [originalOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.confidence, a.rank, a.mode, a.one, w1, w2,
      w32, wn, wb, wc, ws, wp, wm, r.mode]
    omega
  · simp [originalOps, writesIn, Named.Op.lower, opWrite, finishWrites]
  · simp [originalOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.confidence,
      a.rank, a.mode, a.one, originalPart, Args.original, ForestInput.count, Nat.cast_sub (mode_le x)]

/-- The two products read by the final addition are themselves small, even
when their corresponding mode is inactive. -/
theorem selected_bits (r : Room x W) :
    addressBits (originalPart x) ≤ (W.env 0).width ∧
    bits ((x.aux.toNat:ℤ)*(16*2^x.w*((x.l:ℤ)+x.w+(x.b+x.ell)+1))) ≤ (W.env 0).width := by
  have le : x.aux.toNat*x.auxiliary ≤ x.auxiliary :=
    (Nat.mul_le_mul_right _ (mode_le x)).trans_eq (one_mul _)
  have h : bits ((x.aux.toNat*x.auxiliary : ℕ) : ℤ) ≤ (W.env 0).width :=
    (Nat.size_le_size le).trans (x.auxiliary_bits.trans (r.small (by omega)))
  refine ⟨(Nat.size_le_size (originalPart_le x)).trans
    (x.original_bits.trans (r.small (by omega))), ?_⟩
  simpa [Args.auxiliary, Cover.repetitions_eq] using h

theorem auxiliary_block (r : Room x W) (a : Ready x m) (p : Powers x m)
    (o : m 27 = originalPart x) :
    Exact W (block auxiliaryOps) m 9 finishWrites (fun u => u 119 = x.reps) := by
  have hi := r.hi
  have hw := x.w_le
  have he := x.ell_le
  have w1 : bits 1 ≤ (W.env 0).width := r.literal (k := 1) (by decide)
  have w16 : bits 16 ≤ (W.env 0).width := r.literal (k := 16) (by decide)
  have wb : addressBits x.b ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wl : addressBits x.l ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have ww : addressBits x.w ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have we : addressBits x.ell ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have pow : bits ((2:ℤ)^x.w) ≤ x.w+1 := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, Setup.bits_nat, Nat.size_pow]
  have wp := pow.trans (r.small (by unfold Args.scale; omega))
  have wm := (product_bits (show bits 16 ≤ 5 by decide) pow).trans
    (r.small (by unfold Args.scale; omega))
  have wbe : bits ((x.b:ℤ)+x.ell) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add] using r.cast (k := x.b+x.ell) (by unfold Args.scale; omega)
  have wlw : bits ((x.l:ℤ)+x.w) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add] using r.cast (k := x.l+x.w) (by unfold Args.scale; omega)
  have ws : bits ((x.l:ℤ)+x.w+(x.b+x.ell)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add] using
      r.cast (k := x.l+x.w+(x.b+x.ell)) (by unfold Args.scale; omega)
  have wt : bits ((x.l:ℤ)+x.w+(x.b+x.ell)+1) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      r.cast (k := x.l+x.w+(x.b+x.ell)+1) (by unfold Args.scale; omega)
  have wa : bits (16*2^x.w*((x.l:ℤ)+x.w+(x.b+x.ell)+1)) ≤ (W.env 0).width := by
    have h : bits (x.auxiliary : ℤ) ≤ (W.env 0).width :=
      x.auxiliary_bits.trans (r.small (by omega))
    simpa [Args.auxiliary, Cover.repetitions_eq] using h
  obtain ⟨wo, wu⟩ := selected_bits r
  apply Exact.block auxiliaryOps
  · simp [auxiliaryOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.confidence, a.current, a.mode, a.one, a.log,
      a.pad, p.factor, o, w1, w16, wb, wl, ww, we, wp, wm, wbe, wlw, ws, wt, wa, wo, wu, r.mode]
    omega
  · simp [auxiliaryOps, writesIn, Named.Op.lower, opWrite, finishWrites]
  · have eq : originalPart x + x.aux.toNat*x.auxiliary = x.reps := x.reps_eq
    simpa [auxiliaryOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.confidence,
      a.current, a.mode, a.one, a.log, a.pad, p.factor, o, Args.auxiliary, Cover.repetitions_eq]
      using congrArg (Nat.cast : ℕ → ℤ) eq

theorem reserve_block (r : Room x W) (reps : m 119 = x.reps) (cap : m 116 = x.cap)
    (rank : m 141 = x.l) (base : m 118 = x.f) :
    Exact W (block reserveOps) m 3 finishWrites (Reservation x) := by
  have hi := r.hi
  have wr : addressBits x.reps ≤ (W.env 0).width := x.reps_bits.trans (r.small (by omega))
  have wc : addressBits x.cap ≤ (W.env 0).width := x.cap_bits.trans (r.small (by omega))
  have wl : addressBits x.l ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wf : addressBits x.f ≤ (W.env 0).width :=
    r.small (k := x.f.size) (by rw [x.scale_eq]; omega)
  have ws : bits ((x.reps:ℤ)*x.cap) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact x.slots_bits.trans (r.small (by omega))
  have ww : bits ((x.reps:ℤ)*x.cap*x.l) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact x.length_bits.trans (r.small (by omega))
  apply Exact.block reserveOps
  · simp [reserveOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, reps, cap, rank, base, wr, wc, wl, wf, ws, ww]
    omega
  · simp [reserveOps, writesIn, Named.Op.lower, opWrite, finishWrites]
  · constructor <;> simp [reserveOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      reps, cap, rank, base, Args.frontier, Args.slots]

theorem finish_exact (r : Room x W) (a : Ready x m) (p : Powers x m) (s : Shape x m) :
    Exact W finishText m 19 finishWrites (Reservation x) := by
  apply (original_block r a).seq (j := 12)
  intro u fu hu
  have a' := a.frame fu (by simp [finishWrites]; intros; omega)
  have p' : Powers x u :=
    ⟨(fu 103 (by decide)).trans p.records, (fu 116 (by decide)).trans p.limit,
      (fu 21 (by decide)).trans p.factor, (fu 256 (by decide)).trans p.control⟩
  apply (auxiliary_block r a' p' hu).seq (j := 3)
  intro z fz hz
  have fr := fu.trans fz
  exact reserve_block r hz ((fr 116 (by decide)).trans p.limit)
    ((fr 141 (by decide)).trans a.current) ((fr 118 (by decide)).trans s.base)

end CVPRelease.ForestArgs
