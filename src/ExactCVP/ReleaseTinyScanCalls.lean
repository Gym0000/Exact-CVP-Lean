import ExactCVP.ReleaseTinyScanInvariant

/-! # Charged register changes and the physical handoff between the two kernels -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {p : Ports} {n w a j : ℕ} {C : Table n} {b : Vec n}
  {s u y : Memory}

theorem Layout.one (l : Layout W p n) : 1 ≤ (W.env 0).width :=
  address_word (i := 1) ((show 1 ≤ 256 by decide).trans l.room.le)

theorem digit_args (l : Layout W p n) (h : Ready p C b a s) (ha : a < leafCount n) :
    ∃ u, Traced W (block digitOps) s u 2 {211,212} [none,none] ∧
      DigitRAM.Args p.free n a u := by
  have room := l.room
  have wa := address_word (ha.le.trans l.count)
  have wf := address_word l.freeEnd
  have safe : safeBlock W digitOps s := by
    simp [digitOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower,
      instruction, eval, operands, memoryAddresses, Finsupp.update_apply,
      h.ordinal, h.flag, h.input.args.scratch, wa, wf, l.one]
    omega
  have wr : writesIn {211,212} digitOps s := by
    simp [digitOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock digitOps safe wr, rfl,
    Observed.ops _ (by simp [digitOps, Named.Op.lower]) rfl⟩, ?_⟩
  constructor <;> simp [digitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.ordinal, h.flag, h.input.args.scratch, h.input.args.rank]

theorem digit_exact (l : Layout W p n) (h : Ready p C b a s) (ha : a < leafCount n)
    (wide : width n w ≤ (W.env 0).width) :
    ∃ u, Traced W digitCall s u (2 + DigitRAM.ticks n) (kernel p n a)
      ([none,none] ++ DigitRAM.accessLog p.free n a) ∧ Ready p C b a u ∧
      DigitRAM.Output p.free n a u := by
  obtain ⟨m, moved, args⟩ := digit_args l h ha
  obtain ⟨u, pass, done⟩ := DigitRAM.exact_run (l.digit ha wide) args
  have path := (moved.enlarge moves_sub).seq (pass.enlarge (digit_sub (a := a)))
  exact ⟨u, path, h.keep l.toSeparate ha path.frame, done⟩

/-- The offsets consumed by the next call are the very words just written.
Only the cut and matrix registers have to change. -/
theorem back_args (l : Layout W p n) (h : Ready p C b a s) (ha : a < leafCount n)
    (d : DigitRAM.Output p.free n a s) :
    ∃ u, Traced W (block backOps) s u 2 {211,212} [none,none] ∧
      BackRAM.Input (ports p n a) n C b (digits n a) u ∧ u 220 = (leafCount n : ℤ) := by
  have room := l.room
  have wn := address_word l.rank
  have wm := address_word (((Nat.le_add_right ..).trans l.matrixEnd).trans l.freeEnd)
  have safe : safeBlock W backOps s := by
    simp [backOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower,
      instruction, eval, operands, memoryAddresses, Finsupp.update_apply,
      h.flag, h.input.args.rank, h.input.args.matrix, wn, wm, l.one]
    omega
  have wr : writesIn {211,212} backOps s := by
    simp [backOps, writesIn, Named.Op.lower, writeAddress]
  let m := evalBlock backOps s
  have path : Traced W (block backOps) s m 2 {211,212} [none,none] :=
    ⟨ExactRun.ofBlock backOps safe wr, rfl, Observed.ops _ (by simp [backOps, Named.Op.lower]) rfl⟩
  have r := h.keep l.toSeparate ha (path.frame.mono moves_sub)
  have cut : m 211 = (n : ℤ) := by
    simp [m, backOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.flag, h.input.args.rank]
  have mat : m 212 = (p.matrix : ℤ) := by
    simp [m, backOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.flag, h.input.args.matrix]
  refine ⟨m, path, ⟨⟨r.input.args.rank, cut, mat, r.input.args.target, r.dest,
    r.stride, fun _ => r.input.args.scratch, r.flag⟩, r.input.matrix, ?_, ?_⟩,
    (path.frame 220 (by decide)).trans d.count⟩
  · intro i
    simpa only [ports, Nat.mul_one] using r.input.target i
  · intro i
    have := l.high
    have ne : p.free+i.val ∉ ({211,212} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (path.frame _ ne).trans (d.values i)

structure Emitted (p : Ports) (C : Table n) (b : Vec n) (a : ℕ) (s : Memory) : Prop where
  ready : Ready p C b a s
  row : RowAt s (cursor p n a) (candidate C b a)
  count : s 220 = (leafCount n : ℤ)
  cut : s 211 = (n : ℤ)
  matrix : s 212 = (p.matrix : ℤ)

theorem back_exact (l : Layout W p n) (h : Ready p C b a s) (ha : a < leafCount n)
    (f : Fits w C b) (wide : width n w ≤ (W.env 0).width)
    (d : DigitRAM.Output p.free n a s) :
    ∃ u, Traced W backCall s u (2 + BackRAM.backTicks n n) (kernel p n a)
      ([none,none] ++ BackRAM.backLog (ports p n a) C b (digits n a) le_rfl) ∧
      Emitted p C b a u := by
  obtain ⟨m, moved, args, count⟩ := back_args l h ha d
  have bw : BackRAM.width n (payload n w) 1 ≤ (W.env 0).width :=
    (Nat.le_add_left ..).trans wide
  obtain ⟨u, pass, done⟩ := BackRAM.back_exact (l.back ha) le_rfl args (f.small a) bw
  have path := (moved.enlarge moves_sub).seq (pass.enlarge back_sub)
  have high := (l.back ha).outHigh
  have same := pass.frame 220 (by rw [BackRAM.mem_writes]; omega)
  exact ⟨u, path, h.keep l.toSeparate ha path.frame, done.values, same.trans count,
    done.input.args.cut, done.input.args.matrix⟩

#print axioms digit_args
#print axioms digit_exact
#print axioms back_args
#print axioms back_exact

end CVPRelease.TinyScan
