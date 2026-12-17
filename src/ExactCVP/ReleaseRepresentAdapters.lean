import ExactCVP.ReleaseRepresentCode

/-! # The two paid descriptor transitions -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite
open Split (IntTable)
open Edge (ExactRun)

variable {u m n w : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s a v : Mem}

theorem Extra.after_score (h : Extra B s) (lay : Layout W B u m n)
    (fr : SameOutside (ScoreRAM.tableWrites B.work.scores u) s a) : Extra B a := by
  have := lay.score.outHigh
  have keep (j : ℕ) (lo : 230 ≤ j) (hi : j ≤ 235) := fr j (by rw [ScoreRAM.mem_tableWrites]; omega)
  exact ⟨(keep _ (by decide) (by decide)).trans h.keys,
    (keep _ (by decide) (by decide)).trans h.last, (keep _ (by decide) (by decide)).trans h.winner,
    (keep _ (by decide) (by decide)).trans h.best, (keep _ (by decide) (by decide)).trans h.out,
    (keep _ (by decide) (by decide)).trans h.dest⟩

theorem Layout.dim (lay : Layout W B u m n) : n ≤ W.hi :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) lay.parity.win.last.count

theorem parity_safe (lay : Layout W B u m n) (extra : Extra B s)
    (args : ScoreRAM.TableArgs B.matrix B.target B.source B.work.scores m n u s) :
    safeBlock W parityOps s := by
  have room := lay.score.room
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wn : addrBits n ≤ (W.env 0).width := address_word lay.dim
  have wu : addrBits u ≤ (W.env 0).width := address_word lay.parity.win.out.count
  have wp : addrBits B.source ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.score.zEnd)
  have wk : addrBits B.work.keys ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.parity.win.keys.bound)
  have ws : addrBits B.work.scores ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.score.outEnd)
  have wl : addrBits B.work.last ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.parity.win.last.bound)
  have ww : addrBits B.work.winner ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.parity.win.winner.bound)
  have wb : addrBits B.work.best ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.parity.win.best.bound)
  have wi : addrBits B.work.out ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.parity.win.out.bound)
  simp [parityOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands, memoryAddresses,
    Finsupp.update_apply, args.cols, args.coeff, args.count, args.dest, extra.keys, extra.last,
    extra.winner, extra.best, extra.out, wo, wn, wu, wp, wk, ws, wl, ww, wb, wi]
  omega

/-- The data loaded by the parity code are still precisely the original
signed table and the scores just computed by the first pass. -/
theorem parity_exact (lay : Layout W B xs.length m n) (extra : Extra B s)
    (h : ScoreRAM.Written B.matrix B.target B.source B.work.scores w X V xs.get s) :
    ∃ a, ExactRun W (block parityOps) s a 10 parityRegs ∧
      ParityKeys.Input B.source B.work xs (ScoreRAM.scores X V xs.get) a := by
  have wr : writesIn parityRegs parityOps s := by
    simp [parityOps, parityRegs, writesIn, Named.Op.lower, opWrite]
  have path := ExactRun.ofBlock parityOps (parity_safe lay extra h.input.args) wr
  have keep (j : ℕ) (hi : 256 < j) := path.frame j (by
    simp only [parityRegs, Finset.mem_insert, Finset.mem_singleton]
    omega)
  refine ⟨_, path, ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.input.args.count]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, extra.keys]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.input.args.dest]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, extra.last]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, extra.winner]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, extra.best]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, extra.out]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.input.args.cols]
  · simp [parityOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, h.input.args.coeff]
  · intro i j
    have := lay.score.zHigh
    exact (keep _ (by omega)).trans (h.input.zs i j)
  · intro i
    have := lay.score.outHigh
    exact (keep _ (by omega)).trans (h.values i)

theorem parity_run (lay : Layout W B xs.length m n) (extra : Extra B s)
    (h : ScoreRAM.Written B.matrix B.target B.source B.work.scores w X V xs.get s) :
    Runs W (block parityOps) s 10 parityRegs
      (ParityKeys.Input B.source B.work xs (ScoreRAM.scores X V xs.get)) := by
  obtain ⟨_, path, post⟩ := parity_exact lay extra h
  exact path.runs post

/-- State at instruction offset 163, ready to install the gather descriptor. -/
structure Picked (B : Bases) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Spec.Coeff n)) (v : Mem) : Prop where
  dest : v 235 = (B.dest : ℤ)
  selection : ∃ a, ParityKeys.Result a B.source B.work xs (ScoreRAM.scores X V xs.get) v

theorem picked_of_result (lay : Layout W B xs.length m n) (extra : Extra B s)
    (hs : Edge.Fits W.width (ScoreRAM.scores X V xs.get))
    (bridge : SameOutside parityRegs s a)
    (result : ParityKeys.Result a B.source B.work xs (ScoreRAM.scores X V xs.get) v) :
    Picked B X V xs v := by
  have away : 235 ∉ WinnerRAM.buffers B.work xs.length (2^n) := by
    intro mem
    have := lay.parity.win.high mem
    omega
  have low : 235 ∉ ParityKeys.capacity B.work xs.length n := by
    have := lay.parity.win.keys.high
    simp only [ParityKeys.capacity, Finset.mem_union, ParityKeys.mem_packWrites,
      WinnerRAM.capacity, WinnerRAM.mem_regs, Finset.mem_insert, away, or_false]
    omega
  exact ⟨((result.frame.mono (ParityKeys.writes_sub hs)) _ low).trans
    ((bridge _ (by decide)).trans extra.dest), a, result⟩

theorem select_run (lay : Layout W B xs.length m n) (input : Input B X V xs s)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width) :
    Runs W selectText s (selectTicks xs.length m n)
      (selectWrites B xs (ScoreRAM.scores X V xs.get)) (Picked B X V xs) := by
  have hw : W.width ≤ (W.env 0).width := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  apply (ScoreRAM.table_run lay.score input.table fit.matrix fit.target fit.rows (wide.trans hw)).seq
  intro b first done
  have extra := input.extra.after_score lay first
  apply (parity_run lay extra done).seq
  intro c bridge ready
  have hs := fit.scores wide
  exact (ParityKeys.run lay.parity ready (fit.coeff wide) hs).result
    fun _ _ result => picked_of_result lay extra hs bridge result

theorem gather_safe (lay : Layout W B xs.length m n) (h : Picked B X V xs s) :
    safeBlock W gatherOps s := by
  obtain ⟨_, r⟩ := h.selection
  have room := lay.score.room
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wn : addrBits n ≤ (W.env 0).width := address_word lay.dim
  have wk : addrBits (ids X V xs).length ≤ (W.env 0).width :=
    address_word ((ids_le xs).trans lay.parity.win.out.count)
  have wp : addrBits B.source ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.score.zEnd)
  have wi : addrBits B.work.out ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.parity.win.out.bound)
  have wd : addrBits B.dest ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.dest.bound)
  have count : s 220 = ((ids X V xs).length : ℤ) := r.count
  simp [gatherOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands, memoryAddresses,
    Finsupp.update_apply, r.input.base, r.input.dim, r.input.args.out, count, h.dest,
    wo, wn, wp, wi, wk, wd]
  omega

abbrev Ready (B : Bases) (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Spec.Coeff n)) :=
  DistinctRows.GatherInput B.source B.work.out B.dest xs.get (ids X V xs)

theorem gather_setup_exact (lay : Layout W B xs.length m n) (h : Picked B X V xs s) :
    ∃ a, ExactRun W (block gatherOps) s a 6 gatherRegs ∧ Ready B X V xs a := by
  have wr : writesIn gatherRegs gatherOps s := by
    simp [gatherOps, gatherRegs, writesIn, Named.Op.lower, opWrite]
  have path := ExactRun.ofBlock gatherOps (gather_safe lay h) wr
  have keep (j : ℕ) (hi : 256 < j) := path.frame j (by
    simp only [gatherRegs, Finset.mem_insert, Finset.mem_singleton]
    omega)
  obtain ⟨_, r⟩ := h.selection
  have count : s 220 = ((ids X V xs).length : ℤ) := r.count
  refine ⟨_, path, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp [gatherOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      r.input.base, r.input.dim, r.input.args.out, count, h.dest]
  · intro i j
    have := lay.score.zHigh
    exact (keep _ (by omega)).trans (r.input.coeff i j)
  · intro j
    have := lay.parity.win.out.high
    exact (keep _ (by omega)).trans (r.stream.ids j.val j.isLt)

theorem gather_setup (lay : Layout W B xs.length m n) (h : Picked B X V xs s) :
    Runs W (block gatherOps) s 6 gatherRegs (Ready B X V xs) := by
  obtain ⟨_, path, post⟩ := gather_setup_exact lay h
  exact path.runs post

theorem copy_run (lay : Layout W B xs.length m n) (h : Picked B X V xs s)
    (hz : Edge.FitsTable W.width xs.get) :
    Runs W copyText s (copyTicks (ids X V xs).length n) (copyWrites B (ids X V xs).length n)
      (fun v => Ready B X V xs v ∧
        DistinctRows.Materialized v B.dest ((ids X V xs).map xs.get)) := by
  apply (gather_setup lay h).seq
  intro a _ input
  exact DistinctRows.gather_run (lay.gather (ids_le xs)) input lay.parity.win.out.count
    (ParityKeys.coeff_width hz)

#print axioms parity_safe
#print axioms parity_run
#print axioms select_run
#print axioms gather_safe
#print axioms gather_setup
#print axioms copy_run

end CVPRelease.Represent
