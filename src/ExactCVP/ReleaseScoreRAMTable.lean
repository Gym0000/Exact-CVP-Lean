import ExactCVP.ReleaseScoreRAMTableLayout

/-! # Physical loop over coefficient IDs, with one high store per iteration -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open Chunks (blockLog indirect)

variable {W : Window} {s y : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable u n}

def putLog (a : ℕ) (b : ℤ) : Log := [some (.write a b), none, none, none]

noncomputable def cellLog (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ)
    (Z : IntTable u n) (i : Fin u) : Log :=
  coreLog p q (r+i.val*n) X v (Z i) ++ putLog (out+i.val) (scores X v Z i)

/-- The countdown is internal. The first call visits ID zero. -/
noncomputable def tableLog (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ)
    (Z : IntTable u n) : Log :=
  [none,none,none,none] ++ loopLog (fun k => cellLog p q r out X v Z k.rev) u le_rfl

theorem cellLog_length (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (i : Fin u) : (cellLog p q r out X v Z i).length = coreTicks m n + 4 := by
  rw [cellLog, List.length_append, coreLog_length]
  rfl

theorem advance_exact (i : Fin u) (k : ℕ) (hk : k < u) (lay : TableLayout W p q r out m n u)
    (live : Cursor r out n (k+1) i.val s) (stride : s 211 = (n : ℤ))
    {a : ℤ} (value : s 220 = a) (wa : bits a ≤ (W.env 0).width) :
    ∃ b, Traced W (block advanceOps) s b 4 (cellWrites (out+i.val)) (putLog (out+i.val) a) ∧
      Cursor r out n k (i.val+1) b ∧ b (out+i.val) = a ∧ b 220 = a := by
  obtain ⟨lo, hi⟩ := lay.slot i
  have room := lay.room
  have := (lay.select i).zEnd
  have := lay.outEnd
  have wo : bits ((out : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have wr : bits ((r : ℤ)+i.val*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have eff : ((out : ℤ)+i.val).toNat = out+i.val := by omega
  have ne25 : 25 ≠ out+i.val := by omega
  have ne28 : 28 ≠ out+i.val := by omega
  have ne30 : 30 ≠ out+i.val := by omega
  have ne31 : 31 ≠ out+i.val := by omega
  have ne211 : 211 ≠ out+i.val := by omega
  have ne220 : 220 ≠ out+i.val := by omega
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, live.one, live.count, live.ptr, live.dest, stride,
      value, eff, ne25, ne28, ne30, ne31, ne211, wa, wo, wr, wn, wk, one]
    omega
  have writes : writesIn (cellWrites (out+i.val)) advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, Op.writeAddress, cellWrites, mem_lowWrites,
      live.dest, eff]
  refine ⟨_, ⟨ExactRun.ofBlock advanceOps safe writes, rfl, ?_⟩, ?_, ?_, ?_⟩
  · apply Observed.ops _ (by simp [advanceOps, Named.Op.lower])
    simp [advanceOps, putLog, blockLog, Named.Op.lower, Op.instruction, indirect, live.dest,
      value, eff]
  · constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      live.one, live.count, live.ptr, live.dest, stride, eff, ne25, ne28, ne30, ne31, ne211,
      Nat.succ_mul, add_assoc]
  · simp [advanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      live.dest, value, eff, Ne.symm ne28, Ne.symm ne30, Ne.symm ne31]
  · simp [advanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      live.dest, value, eff, ne220]

theorem cell_exact (i : Fin u) (k : ℕ) (hk : k < u) (lay : TableLayout W p q r out m n u)
    (h : TableInput p q r out X v Z s) (live : Cursor r out n (k+1) i.val s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ b, Traced W tableBody s b (coreTicks m n + 4) (cellWrites (out+i.val))
        (cellLog p q r out X v Z i) ∧
      Cursor r out n k (i.val+1) b ∧ b (out+i.val) = scores X v Z i ∧ b 220 = scores X v Z i := by
  obtain ⟨a, call, value, _, _⟩ := core_exact (lay.select i) (h.ready i live) hx hv (hz i) wide
  have stride := (call.frame 211 (by decide)).trans h.args.cols
  obtain ⟨b, put, done⟩ := advance_exact i k hk lay (live.keep call.frame) stride value
    ((score_bits hx hv (hz i)).trans wide)
  have sub : coreWrites ⊆ cellWrites (out+i.val) :=
    (core_sub.trans score_sub).trans (Finset.subset_insert ..)
  exact ⟨b, (call.enlarge sub).seq put, done⟩

theorem table_step (k : Fin u) (lay : TableLayout W p q r out m n u)
    (h : Filling p q r out X v Z (k.val+1) s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ b, Traced W tableBody s b (coreTicks m n + 4) (tableWrites out u)
      (cellLog p q r out X v Z k.rev) ∧ Filling p q r out X v Z k.val b := by
  have ix : k.rev.val = u-(k.val+1) := by simp [Fin.rev]
  have next : k.rev.val+1 = u-k.val := by omega
  have cur := h.cursor
  rw [← ix] at cur
  obtain ⟨b, path, live, stored, last⟩ := cell_exact k.rev k.val k.isLt lay h.input cur hx hv hz wide
  have full := path.enlarge (cell_sub out k.rev)
  refine ⟨b, full, h.input.keep lay full.frame, next ▸ live, ?_, ?_⟩
  · intro j hj
    by_cases same : j = k.rev
    · subst j
      exact stored
    have := (lay.slot j).1
    have ne : j.val ≠ k.rev.val := fun e => same (Fin.ext e)
    have free : out+j.val ∉ cellWrites (out+k.rev.val) := by
      rw [cellWrites, Finset.mem_insert, mem_lowWrites]
      omega
    exact (path.frame _ free).trans (h.written j (by omega))
  · intro j hj
    have eq : j = k.rev := Fin.ext (by omega)
    rw [eq]
    exact last

/-- Exit cursors are exactly one past both buffers, also for zero stride
and for an empty table. The last score remains available when u is positive. -/
structure Written (p q r out w : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (s : Memory) : Prop where
  input : TableInput p q r out X v Z s
  values : RowAt s out (scores X v Z)
  bound : ∀ i : Fin u, bits (s (out+i.val)) ≤ scoreWidth w m n
  endpoints : Cursor r out n 0 u s
  last : ∀ i : Fin u, i.val+1 = u → s 220 = scores X v Z i
  control : s ctl = 1

theorem table_exact (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ b, Traced W tableText s b (tableTicks u m n) (tableWrites out u)
      (tableLog p q r out X v Z) ∧ Written p q r out w X v Z b := by
  obtain ⟨a, init, _, first⟩ := table_init lay h
  have hu : u ≤ W.hi := (Nat.le_add_left ..).trans lay.outEnd
  obtain ⟨b, loop, done, control⟩ := Traced.countdown (reg := 30) (b := tableBody)
    (I := Filling p q r out X v Z) (f := fun k : Fin u => cellLog p q r out X v Z k.rev)
    lay.room (table_ctrl out u) hu (fun _ => cellLog_length ..)
    (fun _ _ inv => inv.cursor.count) (fun _ _ inv => inv.control lay)
    (fun k _ inv => table_step k lay inv hx hv hz wide) first
  have vals : RowAt b out (scores X v Z) := fun i => done.written i i.isLt
  refine ⟨b, (init.enlarge Finset.subset_union_left).seq loop, done.input, vals, ?_,
    done.cursor, done.last, control⟩
  intro i
  rw [vals i]
  exact score_bits hx hv (hz i)

theorem table_run (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Runs W tableText s (tableTicks u m n) (tableWrites out u) (Written p q r out w X v Z) := by
  obtain ⟨_, path, result⟩ := table_exact lay h hx hv hz wide
  exact path.runs result

theorem table_placed (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (tableProgram a.pc)) (L : ℕ) (limit : a.pc + 44 ≤ L) :
    ∃ b : State, b.pc = a.pc + 44 ∧ b.halted = false ∧ Written p q r out w X v Z b.mem ∧
      Span W L P a b (tableTicks u m n) ∧ b.time ≤ a.time + W.unit L * tableTicks u m n ∧
      WritePrefix P a (tableTicks u m n) (tableWrites out u) ∧
      ∀ k ≤ tableTicks u m n, ∀ c ∈ (run P k a).support, SameOutside (tableWrites out u) s c.mem := by
  obtain ⟨_, path, result⟩ := table_exact lay h hx hv hz wide
  exact path.placed (post := Written p q r out w X v Z) result P a mem live code L limit

#print axioms cell_exact
#print axioms table_exact
#print axioms table_run
#print axioms table_placed

end CVPRelease.ScoreRAM
