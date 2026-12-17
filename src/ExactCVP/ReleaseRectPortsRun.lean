import ExactCVP.ReleaseRectPortsCode

/-! # Exact execution and the physical frame of the port adapter -/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)

open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}

/-- All operations read direct registers. The array contents can have arbitrary width. -/
theorem exact_run (layout : Space p n a b v m q) (e : Args p n a b v m s)
    (room : top p n a b v m ≤ W.hi) :
    ∃ u, ExactRun W text s u ticks writes ∧ Ports p n a b v m u := by
  unfold top at room
  have high := layout.high
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have word (i : ℕ) (hi : i ≤ W.hi) : addressBits i ≤ (W.env 0).width := address_word hi
  have wa := word a (by omega)
  have wb := word b (by omega)
  have wv := word v (by omega)
  have wm := word m (by omega)
  have wf := word p.free (by omega)
  have wx := word p.x (layout.x.start.trans (by omega))
  have wy := word p.y (layout.y.start.trans (by omega))
  have safe : safeBlock W countOps s := by
    simp [countOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, e.dual.lenY, e.dual.lenX, e.caller.count,
      e.caller.dim, e.dual.x, e.dual.y, e.dual.free, wa, wb, wv, wm, wx, wy, wf, zero]
    omega
  have wr : writesIn writes countOps s := by
    simp [countOps, writesIn, Named.Op.lower, writeAddr, mem_writes]
  have first := ExactRun.ofBlock _ safe wr
  have saved := e.keep first.frame
  have temp : evalBlock countOps s 133 = 0 := by
    simp [countOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply]
  have wn := word n (by omega)
  have wc := word p.coeff (layout.coeff.start.trans (by omega))
  have wi := word p.mid (layout.mid.start.trans (by omega))
  have wj := word p.diff (layout.diff.start.trans (by omega))
  have wo := word p.other (layout.other.start.trans (by omega))
  have wh := word p.shift (layout.shift.start.trans (by omega))
  have wz := word p.z (layout.z.start.trans (by omega))
  have safe' : safeBlock W baseOps (evalBlock countOps s) := by
    simp [baseOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, temp, saved.caller.rank, saved.caller.coeff,
      saved.dual.mid, saved.dual.diff, saved.caller.other, saved.caller.shift,
      saved.caller.scored, wn, wc, wi, wj, wo, wh, wz, zero]
    omega
  have wr' : writesIn writes baseOps (evalBlock countOps s) := by
    simp [baseOps, writesIn, Named.Op.lower, writeAddr, mem_writes]
  refine ⟨_, first.seq (ExactRun.ofBlock _ safe' wr'), ?_⟩
  constructor <;> simp [baseOps, countOps, evalBlock, Named.Op.lower, evalOp,
    Finsupp.update_apply, e.caller.rank, e.caller.coeff, e.dual.mid, e.dual.diff,
    e.caller.other, e.caller.shift, e.caller.scored, e.dual.lenY, e.dual.lenX,
    e.caller.count, e.caller.dim, e.dual.x, e.dual.y, e.dual.free]

theorem runs (e : Live p C D R h s) (room : top p n a b v m ≤ W.hi) :
    Runs W text s ticks writes (fun u => Raw p C D R h u ∧ Live p C D R h u) := by
  obtain ⟨_, path, ports⟩ := exact_run e.space e.args room
  have kept := e.keep path.frame
  exact path.runs ⟨kept.raw ports, kept⟩

/-- The physical machine, its exact deterministic trace, and the installed
arguments for the next call all refer to the same state. -/
structure Return (H : Program) (p : Bank) (C : Twice.Cleared m n)
    (D : RecoverRows.Arrays n a b q) (R : Twice.Tables n a b v)
    (h : Spec.Coeff n) (t y : State) : Prop where
  input : Live p C D R h t.mem
  physical : Incumbent.Return (window p n a b v m) (t.pc+15) H t y 15 ticks writes
  path : ExactRun (window p n a b v m) text t.mem y.mem ticks writes
  paid : Adaptive.Move H writes (budget p n a b v m t.pc) t y ⟨ticks,y.time-t.time⟩
  raw : Raw p C D R h y.mem

theorem placed (e : Live p C D R h t.mem) (live : t.halted = false)
    (here : Guest.Placed H t.pc (code t.pc)) : ∃ y, Return H p C D R h t y := by
  obtain ⟨u, path, ports⟩ := exact_run (W := window p n a b v m) e.space e.args le_rfl
  obtain ⟨y, ret, eq⟩ := Incumbent.place (L := t.pc+15) path live here le_rfl
  subst u
  have time := ret.span.time
  rw [fee_eq] at time
  exact ⟨y, e, ret, path, ret.move le_rfl time, (e.keep path.frame).raw ports⟩

theorem Return.run_eq (r : Return H p C D R h t y) : run H ticks t = PMF.pure y :=
  r.physical.span.run

theorem Return.time (r : Return H p C D R h t y) :
    y.time ≤ t.time + fee p n a b v m t.pc :=
  Nat.sub_le_iff_le_add'.mp r.paid.bound.2

theorem Return.width (r : Return H p C D R h t y) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds H t ticks (top p n a b v m)
      (addrWidth p n a b v m t.pc + 2) := by
  rw [← width_eq]
  exact r.physical.span.prefix

theorem Return.runs (r : Return H p C D R h t y) :
    Runs (window p n a b v m) text t.mem ticks writes
      (fun u => u = y.mem ∧ Raw p C D R h u ∧ Live p C D R h u) :=
  r.path.runs ⟨rfl, r.raw, r.input.keep r.path.frame⟩

theorem Return.inputs (r : Return H p C D R h t y) :
    ∀ j ≤ ticks, ∀ w ∈ (run H j t).support, SameOutside writes t.mem w.mem ∧
      Live p C D R h w.mem ∧ w.mem 22 = t.mem 22 ∧
      (∀ i, 134 ≤ i → i < 200 → w.mem i = t.mem i) ∧
      ∀ i ≥ 265, w.mem i = t.mem i := by
  intro j hj w hw
  have fr := r.physical.frame j hj w hw
  exact ⟨fr, r.input.keep fr, fr _ (by rw [mem_writes]; decide),
    fun i _ _ => fr i (by rw [mem_writes]; omega), fun i _ => fr i (by rw [mem_writes]; omega)⟩

#print axioms exact_run
#print axioms runs
#print axioms placed
#print axioms Return.width
#print axioms Return.inputs

end CVPRelease.RectPorts
