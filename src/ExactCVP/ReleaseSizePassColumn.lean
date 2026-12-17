import ExactCVP.ReleaseSizePassHeader

/-! # One complete cut, solve, scatter and advance -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

/-- To compare the bounded and exact contracts, place a halt just past
the returning text. A shorter live return would force the other run to
be halted. This comparison placement imposes no condition on the caller. -/
theorem return_le {t : Text} {u : Mem} {b : ℕ}
    (first : Steps W t s y k) (other : Steps W t s u b) : k ≤ b := by
  by_contra! lt
  let x : MachineState := ⟨0, s, false, 0, 0⟩
  let body := fragment ctl (lowered t) 0
  let P := body ++ [.halt]
  have code : At P 0 body := (LinftySVP.Algorithm.Structured.At.self P).left
  obtain ⟨v, _, _, running, long⟩ := first x rfl
  obtain ⟨z, _, pc, live, short⟩ := other x rfl
  have stop : P[z.pc]? = some .halt := by
    have exit : z.pc = body.length := by simpa [x, body] using pc
    rw [exit]
    simp [P]
  have path := (long P rfl code _ le_rfl).run
  rw [show k = b + (1 + (k-b-1)) by omega, LinftySVP.Algorithm.run_add, (short P rfl code _ le_rfl).run,
    PMF.pure_bind, LinftySVP.Algorithm.run_add, LinftySVP.Algorithm.run_one, 
    LinftySVP.Algorithm.step_halt _ _ (live rfl) stop, PMF.pure_bind,
    LinftySVP.Algorithm.run_halted _ _ _ rfl] at path
  have mem : v ∈ (PMF.pure v).support := by simp
  rw [← path, PMF.mem_support_pure_iff] at mem
  have hv := running rfl
  rw [mem] at hv
  contradiction

def callLog (a d : ℕ) (C : Table n) (j : Fin n) : Log :=
  BackRAM.backLog (BackRAM.columnPorts a (d+n*n) j) C (BackRAM.column C j)
    (fun _ => 0) j.isLt.le

def columnLog (a d : ℕ) (C : Table n) (j : Fin n) : Log :=
  ([none,none] ++ callLog a d C j) ++ (scatterLog d C j ++ [none])

/-- Use the result, frame and write prefix of the column ABI. Its step
count agrees with the exact backsolve contract, which also records every
indirect access. In particular the clearing pass runs at cut zero. -/
theorem call_exact (j : Fin n) (l : Layout W a d n) (h : Inv a d C k s)
    (args : BackRAM.Args (BackRAM.columnPorts a (d+n*n) j) n j.val s)
    (fit : FitsTable w C) (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W BackRAM.backText s y (BackRAM.backTicks n j.val)
      (work d n) (callLog a d C j) ∧ Inv a d C k y ∧ Ready d C j y := by
  obtain ⟨y, b, steps, budget, result, frame, pre⟩ :=
    BackRAM.column_run j l.buffers args h.fixed.input.cache fit wide
  obtain ⟨_, reference, _⟩ := BackRAM.back_exact (l.buffers.columnLayout j) j.isLt.le
    (BackRAM.column_input args h.fixed.input.cache) (BackRAM.column_small j fit) wide
  have eq := Nat.le_antisymm budget (return_le reference.steps steps)
  subst b
  have path : ExactRun W BackRAM.backText s y (BackRAM.backTicks n j.val)
      (BackRAM.writes (d+n*n) n) := ⟨steps, frame, pre⟩
  have inv := h.keep l (path.frame.mono call_sub)
    (fun r hr hr' => path.frame _ (by rw [BackRAM.mem_writes]; omega))
  exact ⟨y, ⟨path.enlarge call_sub, reference.length, reference.accesses⟩, inv,
    inv.fixed.input.dim, inv.fixed.input.dest, inv.fixed.one, inv.fixed.scratch,
    result.input.args.cut, result.values⟩

theorem advance_exact (hk : k < n) (l : Layout W a d n)
    (h : Fixed a d C s) (cnt : s 234 = ((k+1 : ℕ) : ℤ)) (done : Built d C (n-k) s) :
    ∃ y, Traced W (block advanceOps) s y 1 (writes d n) [none] ∧ Inv a d C k y := by
  have room := l.room
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : wordBits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hk.trans_le l.bound)
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instr, operands, memoryAddresses,
      h.one, cnt, wc]
    omega
  have wr : writesIn {234} advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddr]
  have path := ExactRun.ofBlock advanceOps safe wr
  refine ⟨_, ⟨path.enlarge (Finset.singleton_subset_iff.mpr (low_sub (by decide))), rfl,
    Observed.ops _ (by simp [advanceOps, Named.Op.lower]) rfl⟩,
    h.keep l (path.frame.mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))),
    ?_, done.keep l (fun r hr _ => path.frame r (by simp; omega))⟩
  simp [advanceOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, h.one, cnt]

theorem column_exact (k : Fin n) (l : Layout W a d n) (h : Inv a d C (k.val+1) s)
    (fit : FitsTable w C) (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W columnBody s y (columnTicks n k.rev.val) (writes d n)
      (columnLog a d C k.rev) ∧ Inv a d C k.val y := by
  have idx : k.rev.val = n-(k.val+1) := by simp [Fin.rev]
  obtain ⟨u, select, first, args⟩ := select_exact k.rev idx k.isLt l h
  obtain ⟨v, solve, second, ready⟩ := call_exact k.rev l first args fit wide
  have earlier := second.built
  rw [← idx] at earlier
  obtain ⟨x, scatter, full⟩ := scatter_exact l ready earlier fit wide
  rw [show k.rev.val+1 = n-k.val by omega] at full
  have active := scatter.enlarge scatter_sub
  have stable := second.fixed.keep l (active.frame.mono (Finset.subset_insert ..))
  have := l.dest
  have cnt := (active.frame 234 (by rw [mem_work]; omega)).trans second.count
  obtain ⟨y, adv, done⟩ := advance_exact k.isLt l stable cnt full
  exact ⟨y, ((select.seq solve).enlarge work_sub).seq ((active.enlarge work_sub).seq adv), done⟩

#print axioms return_le
#print axioms call_exact
#print axioms column_exact

end CVPRelease.SizePass
