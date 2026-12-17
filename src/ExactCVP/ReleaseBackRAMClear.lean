import ExactCVP.ReleaseBackRAMStore

/-! # A physical reverse clearing pass from arbitrary memory -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt ExactRun Observed Log loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

variable {W : Window} {s : Mem} {p : Ports} {n k : ℕ}

def clearLog (p : Ports) (n : ℕ) : Log :=
  [none,none,none,none,none] ++ loopLog (fun i : Fin n => [none] ++ putLog p i 0) n le_rfl

structure Clearing (p : Ports) (n j : ℕ) (s : Mem) : Prop where
  live : Live p n j s
  zero : s 22 = 0
  tail : ∀ i : Fin n, j ≤ i.val → s (p.out+i.val) = 0

theorem Clearing.control {j : ℕ} (h : Clearing p n j s) (l : Layout W p n) :
    Clearing p n j (s.update ctl 1) := by
  have := l.outHigh
  refine ⟨h.live.control, ?_, fun i hi => ?_⟩
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.zero]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.tail i hi,
      show p.out+i.val ≠ 256 by omega]

theorem clear_step (i : Fin n) (l : Layout W p n) (h : Clearing p n (i.val+1) s) :
    ∃ y, Traced W clearBody s y 3 (writes p.out n) ([none] ++ putLog p i 0) ∧
      Clearing p n i.val y := by
  have room := l.room
  have wc : wordBits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (i.isLt.trans_le l.bound)
  have one : wordBits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W decOps s := by
    simp [decOps, safeBlock, safeOp, Named.Op.lower, instr, operands, memoryAddresses,
      h.live.count, h.live.one, wc, one]
    omega
  have wr : writesIn scratch decOps s := by
    simp [decOps, writesIn, Named.Op.lower, writeAddr, mem_scratch]
  let a := evalBlock decOps s
  have dec : Traced W (block decOps) s a 1 scratch [none] :=
    ⟨ExactRun.ofBlock decOps safe wr, rfl, Observed.ops _ (by simp [decOps, Named.Op.lower]) rfl⟩
  have live : Live p n i.val a := by
    constructor <;> simp [a, decOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      h.live.count, h.live.one, h.live.ptr, h.live.dim]
  have zero : a 22 = 0 := by
    simp [a, decOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, h.zero]
  obtain ⟨y, put, next, stored, acc⟩ := put_exact i l live zero (Nat.zero_le _)
  refine ⟨y, (dec.enlarge scratch_sub).seq (put.enlarge (put_sub p i)), next, acc, ?_⟩
  intro j hj
  by_cases eq : j = i
  · exact eq.symm ▸ stored
  · have := l.outHigh
    have : j.val ≠ i.val := mt Fin.ext eq
    exact (put_other l put.frame eq).trans
      ((dec.frame _ (by rw [mem_scratch]; omega)).trans (h.tail j (by omega)))

/-- One actual zero store to every output word, before any indirect read. -/
theorem clear_exact (l : Layout W p n) (args : Args p n k s) :
    ∃ y, Traced W clearText s y (clearTicks n) (writes p.out n) (clearLog p n) ∧
      Live p n 0 y ∧ RowAt y p.out (fun _ : Fin n => 0) ∧ y ctl = 1 := by
  obtain ⟨a, init, live, zero⟩ := init_exact l args
  have start : Clearing p n n a := ⟨live, zero, fun i hi => (i.isLt.not_ge hi).elim⟩
  obtain ⟨y, path, done, last⟩ := Traced.countdown (reg := 26) (b := clearBody)
    (I := Clearing p n) (k := 3) (f := fun i : Fin n => [none] ++ putLog p i 0)
    l.room (ctrl_mem (p := p) (n := n)) l.bound (fun _ => rfl)
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control l)
    (fun i _ inv => clear_step i l inv) start
  exact ⟨y, (init.enlarge scratch_sub).seq path, done.live, fun i => done.tail i (Nat.zero_le _),
    last⟩

#print axioms clear_exact

end CVPRelease.BackRAM
