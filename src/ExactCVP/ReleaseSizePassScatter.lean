import ExactCVP.ReleaseSizePassCell

/-! # Scattering a correction vector into a strided output column -/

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

def scatterWrites (d n : ℕ) := rowRegs ∪ rg d (n*n)

theorem mem_scatter {r : ℕ} : r ∈ scatterWrites d n ↔
    (r = 256 ∨ (235 ≤ r ∧ r < 239)) ∨ (d ≤ r ∧ r < d+n*n) := by
  rw [scatterWrites, Finset.mem_union, mem_rowRegs, mem_rg]

theorem row_sub : rowRegs ⊆ scatterWrites d n := Finset.subset_union_left

def cellLog (d : ℕ) (C : Table n) (j i : Fin n) : Log :=
  ([none,none,none,none] ++ valueLog d C i j) ++ storeLog d C i j

def scatterLog (d : ℕ) (C : Table n) (j : Fin n) : Log :=
  [none] ++ loopLog (cellLog d C j) n le_rfl

structure Ready (d : ℕ) (C : Table n) (j : Fin n) (s : Mem) : Prop where
  dim : s 230 = (n : ℤ)
  dest : s 232 = (d : ℤ)
  one : s 233 = 1
  ptr : s 214 = ((d+n*n : ℕ) : ℤ)
  col : s 211 = (j.val : ℤ)
  cells : RowAt s (d+n*n) (correction C j)

variable {j : Fin n}

theorem Ready.keep (h : Ready d C j s) (l : Layout W a d n)
    (fr : SameOutside (scatterWrites d n) s y) : Ready d C j y := by
  have := l.dest
  have reg (r : ℕ) (hr : r < 235) : y r = s r := by
    apply fr
    rw [mem_scatter]
    omega
  refine ⟨(reg _ (by decide)).trans h.dim, (reg _ (by decide)).trans h.dest,
    (reg _ (by decide)).trans h.one, (reg _ (by decide)).trans h.ptr,
    (reg _ (by decide)).trans h.col, ?_⟩
  exact fun i => (fr _ (by rw [mem_scatter]; omega)).trans (h.cells i)

structure Rows (d : ℕ) (C : Table n) (j : Fin n) (k : ℕ) (s : Mem) : Prop where
  ready : Ready d C j s
  count : s 235 = (k : ℤ)
  left : Built d C j.val s
  tail : ∀ i : Fin n, k ≤ i.val → s (d+i.val*n+j.val) = Backsolve.change C i j

theorem Rows.control (h : Rows d C j k s) (l : Layout W a d n) :
    Rows d C j k (s.update ctl 1) := by
  have fr := (SameOutside.refl rowRegs s).update (by decide : ctl ∈ rowRegs) 1
  have same (r : ℕ) (hr : 256 < r) := fr r (by rw [mem_rowRegs]; omega)
  refine ⟨h.ready.keep l (fr.mono row_sub), ?_, h.left.keep l (fun r hr _ => same r hr), ?_⟩
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, h.count]
  · exact fun i hi => (same _ (l.slot i j).1).trans (h.tail i hi)

theorem scatter_step (i : Fin n) (l : Layout W a d n) (h : Rows d C j (i.val+1) s)
    (fit : FitsTable w C) (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W scatterBody s y 11 (scatterWrites d n) (cellLog d C j i) ∧
      Rows d C j i.val y := by
  obtain ⟨x, idx, row, diag⟩ := delta_exact i j l h.ready.one h.count h.ready.col wide
  have rx := h.ready.keep l (idx.frame.mono row_sub)
  obtain ⟨u, sub, res⟩ := value_exact i j l rx.ptr row diag rx.cells fit wide
  have path := idx.seq (sub.enlarge (by decide : ({236,237} : Finset ℕ) ⊆ rowRegs))
  have ru := h.ready.keep l (path.frame.mono row_sub)
  obtain ⟨y, put, value, count⟩ := store_exact i j l ru.dim ru.dest
    ((sub.frame _ (by decide)).trans row) ru.col res fit wide
  have incl : ({238,d+i.val*n+j.val} : Finset ℕ) ⊆ scatterWrites d n := by
    have := (l.slot i j).2.1
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_scatter]
    omega
  have all := (path.enlarge row_sub).seq (put.enlarge incl)
  have keep (r c : Fin n) (ne : r ≠ i ∨ c ≠ j) :
      y (d+r.val*n+c.val) = s (d+r.val*n+c.val) := by
    have high := (l.slot r c).1
    have diff : d+r.val*n+c.val ≠ d+i.val*n+j.val := by
      intro eq
      obtain ⟨er, ec⟩ := slot_inj eq
      exact ne.elim (fun f => f er) (fun f => f ec)
    exact (put.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (path.frame _ (by rw [mem_rowRegs]; omega))
  refine ⟨y, all, h.ready.keep l all.frame, count, ?_, ?_⟩
  · intro r c hc
    exact (keep r c (.inr (Fin.ne_of_val_ne hc.ne))).trans (h.left r c hc)
  · intro r hr
    by_cases eq : r = i
    · subst r
      exact value
    have ne : r.val ≠ i.val := mt Fin.ext eq
    exact (keep r j (.inl eq)).trans (h.tail r (by omega))

theorem start_exact (l : Layout W a d n) (h : Ready d C j s) (before : Built d C j.val s) :
    ∃ y, Traced W (block startOps) s y 1 (scatterWrites d n) [none] ∧ Rows d C j n y := by
  have room := l.room
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word l.bound
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instr, operands, memoryAddresses,
      h.dim, h.one, wn]
    omega
  have wr : writesIn rowRegs startOps s := by
    simp [startOps, writesIn, Named.Op.lower, writeAddr, mem_rowRegs]
  have path := ExactRun.ofBlock startOps safe wr
  refine ⟨_, ⟨path.enlarge row_sub, rfl, Observed.ops _ (by simp [startOps, Named.Op.lower])
    rfl⟩, h.keep l (path.frame.mono row_sub), ?_, before.keep l ?_, fun i hi =>
      (i.isLt.not_ge hi).elim⟩
  · simp [startOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, h.dim, h.one]
  · exact fun r hr _ => path.frame r (by rw [mem_rowRegs]; omega)

/-- Every row gets one store, even when the answer is known to be zero. -/
theorem scatter_exact (l : Layout W a d n) (h : Ready d C j s) (before : Built d C j.val s)
    (fit : FitsTable w C) (wide : BackRAM.width n w n ≤ (W.env 0).width) :
    ∃ y, Traced W scatterText s y (scatterTicks n) (scatterWrites d n) (scatterLog d C j) ∧
      Built d C (j.val+1) y := by
  obtain ⟨x, init, first⟩ := start_exact l h before
  obtain ⟨y, loop, done, _⟩ := Traced.countdown (reg := 235) (b := scatterBody)
    (I := Rows d C j) (k := 11) (f := cellLog d C j) l.room (row_sub (by decide)) l.bound
    (fun _ => rfl) (fun _ _ inv => inv.count) (fun _ _ inv => inv.control l)
    (fun i _ inv => scatter_step i l inv fit wide) first
  refine ⟨y, init.seq loop, ?_⟩
  intro r c hc
  by_cases eq : c = j
  · subst c
    exact done.tail r (Nat.zero_le _)
  have ne : c.val ≠ j.val := mt Fin.ext eq
  exact done.left r c (by omega)

theorem scatter_order (d : ℕ) (C : Table n) (j : Fin n) :
    ScoreRAM.stores (scatterLog d C j) =
      List.ofFn (fun r : Fin n => (d+r.rev.val*n+j.val, Backsolve.change C r.rev j)) := by
  rw [scatterLog, ScoreRAM.stores_append, ScoreRAM.loop_stores
    (fun i : Fin n => (d+i.val*n+j.val, Backsolve.change C i j)) (fun _ => rfl)]
  rfl

#print axioms scatter_exact
#print axioms scatter_order

end CVPRelease.SizePass
