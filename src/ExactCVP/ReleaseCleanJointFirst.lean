import ExactCVP.ReleaseCleanJointLayout

/-! # Recovering the source score pointer from the actual representative pass -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y v z : Mem}

theorem Saved.keep (h : Saved c dst s)
    (keep : ∀ i, 240 ≤ i → i ≤ 247 → v i = s i) : Saved c dst v :=
  ⟨(keep _ (by decide) (by decide)).trans h.a, (keep _ (by decide) (by decide)).trans h.d,
   (keep _ (by decide) (by decide)).trans h.e, (keep _ (by decide) (by decide)).trans h.b,
   (keep _ (by decide) (by decide)).trans h.q, (keep _ (by decide) (by decide)).trans h.scores,
   (keep _ (by decide) (by decide)).trans h.ids, (keep _ (by decide) (by decide)).trans h.dest⟩

theorem represent_protected (l : Represent.Layout W B xs.length m n)
    (hs : Edge.Fits W.width (ScoreRAM.scores X V xs.get))
    (fr : SameOutside (Represent.writes B X V xs) s v)
    (j : ℕ) (lo : 220 < j) (hi : j < 256) : v j = s j := by
  have buffers : j ∉ WinnerRAM.buffers B.work xs.length (2^n) :=
    fun h => by have := l.parity.win.high h; omega
  have parity : j ∉ ParityKeys.capacity B.work xs.length n := by
    have := l.parity.win.keys.high
    simp only [ParityKeys.capacity, Finset.mem_union, ParityKeys.mem_packWrites,
      WinnerRAM.capacity, WinnerRAM.mem_regs, Finset.mem_insert, buffers, or_false]
    omega
  have pk : j ∉ ParityKeys.writes B.work xs (ScoreRAM.scores X V xs.get) :=
    fun h => parity (ParityKeys.writes_sub hs h)
  have := l.score.outHigh
  have := l.dest.high
  apply fr
  simp only [Represent.writes, Represent.selectWrites, Represent.copyWrites, Finset.mem_union,
    ScoreRAM.mem_tableWrites, Represent.parityRegs, Finset.mem_insert, Finset.mem_singleton,
    Represent.mem_gatherRegs, DistinctRows.mem_gatherWrites, pk, or_false]
  omega

/-- 212 was loaded by Represent.parityOps, and is still live after the
representative row gather. No duplicate input score pointer is needed. -/
structure First (s : Mem) (B : Bases) (c : Params) (dst : ℕ) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) (v : Mem) : Prop where
  result : Represent.Result s B A t X V xs v
  pointer : v 212 = (B.work.scores : ℤ)
  saved : Saved c dst v

theorem represent_run (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) :
    Runs W Represent.text s (Represent.ticksFor xs.length m n (ids X V xs).length)
      (Represent.writes B X V xs) (First s B c dst A t X V xs) := by
  have hw := score_width wide
  have hs := fit.scores hw
  apply (Represent.select_run l.original input.original fit hw).seq
  intro a sel picked
  apply (Represent.copy_run l.original picked (fit.coeff hw)).result
  rintro b copy ⟨ready, dense⟩
  have out := Represent.output_of_copy l.original input.original hs sel picked copy ready dense
  obtain ⟨_, h⟩ := picked.selection
  have := l.original.dest.high
  refine ⟨out.result scale, (copy 212 ?_).trans h.input.args.scores, input.saved.keep ?_⟩
  · rw [Represent.copyWrites, Finset.mem_union, Represent.mem_gatherRegs,
      DistinctRows.mem_gatherWrites]
    omega
  · exact fun i lo hi => represent_protected l.original hs out.frame i (by omega) (by omega)

/-- Input to the one-word gather, with both the descriptor and the resident
arrays certified. The high coefficient table stays available for the trim. -/
structure Ready (B : Bases) (c : Params) (dst : ℕ) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) (v : Mem) : Prop where
  input : DistinctRows.GatherInput B.work.scores B.work.out c.scores (column X V xs) (ids X V xs) v
  saved : Saved c dst v
  stride : v 211 = (n : ℤ)
  source : v 214 = (B.dest : ℤ)
  rows : Edge.TableAt v B.dest (representatives A t xs).get

open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

theorem score_safe (l : Layout W B c dst xs.length m n) (h : First s B c dst A t X V xs v) :
    safeBlock W scoreOps v := by
  have args := h.result.output.ready.args
  have room := l.original.score.room
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wn : addrBits n ≤ (W.env 0).width := address_word l.original.dim
  have wr : addrBits B.dest ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.original.dest.bound)
  have ws : addrBits B.work.scores ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.original.score.outEnd)
  have wd : addrBits c.scores ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.scoreEnd)
  simp [scoreOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
    memoryAddresses, Finsupp.update_apply, args.stride, args.dest, h.pointer, h.saved.scores,
    wo, wn, wr, ws, wd]
  omega

theorem score_setup (l : Layout W B c dst xs.length m n) (h : First s B c dst A t X V xs v) :
    ∃ y, ExactRun W (block scoreOps) v y 6 scoreRegs ∧ Ready B c dst A t X V xs y := by
  have wr : writesIn scoreRegs scoreOps v := by
    simp [scoreRegs, scoreOps, writesIn, Named.Op.lower, opWrite]
  have path := ExactRun.ofBlock scoreOps (score_safe l h) wr
  have keep (j : ℕ) (hi : 220 < j) := path.frame j (by
    simp only [scoreRegs, Finset.mem_insert, Finset.mem_singleton]
    omega)
  have args := h.result.output.ready.args
  refine ⟨_, path, ⟨?_, ?_, ?_⟩, h.saved.keep (fun j lo _ => keep j (by omega)), ?_, ?_, ?_⟩
  · constructor <;> simp [scoreOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      h.pointer, h.saved.scores, args.count, args.stream]
  · intro i j
    have := l.original.score.outHigh
    have hj : j.val = 0 := by omega
    rw [Nat.mul_one, hj, Nat.add_zero]
    exact (keep _ (by omega)).trans (h.result.output.values i)
  · intro i
    have := l.original.parity.win.out.high
    exact (keep _ (by omega)).trans (h.result.output.ready.read i)
  · simp [scoreOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, args.stride]
  · simp [scoreOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, args.dest]
  · intro i j
    have := l.original.dest.high
    exact (keep _ (by omega)).trans (h.result.rows.table i j)

#print axioms represent_run
#print axioms score_setup

end CVPRelease.CleanJoint
