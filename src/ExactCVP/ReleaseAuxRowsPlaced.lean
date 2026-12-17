import ExactCVP.ReleaseAuxRowsTrace

/-! # Arbitrary placement and prefix accounting -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open LinftySVP.Algorithm (run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}
variable {k B : ℕ}

abbrev price (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c) (F pc : ℕ) :=
  fee (15*d+r) c q.J F (CacheLeaf.shearBits C q) pc

/-- One host path, with the two inner executions and the same endpoint
for the normalized data, the charged instructions and the write prefix. -/
structure Execution (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (P : Program) (s z : State) (k : ℕ) : Prop where
  zero : d = 0
  paid : PickRow.Charged (machineWindow C q F) P text s z k (budget C q)
    (price C q F s.pc) (writes d r c q.J F)
  parts : Subruns C q src F P s z k
  data : ShearRAM.DataBound (machineWindow C q F) P s k
  result : Result C q src F s.mem z.mem

theorem uniform (hd : d = 0) (level : q.J = j+1)
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (h : Input (cache D X y) q.hk j src F s.mem) (live : s.halted = false) :
    ∃ z k, ∀ P, At P s.pc (image s.pc) →
      Execution (cache D X y) q src F P s z k := by
  obtain ⟨z,k,p⟩ := path hd level rep full h live
  refine ⟨z,k,fun P site => ?_⟩
  obtain ⟨host,calls⟩ := p.calls.physical hd h.front site
  exact ⟨hd, p.whole.charge clean p.count le_rfl site, calls, host.data,
    p.result hd h.toPacked⟩

theorem placed (hd : d = 0) (level : q.J = j+1)
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (h : Input (cache D X y) q.hk j src F s.mem) (live : s.halted = false)
    (site : At P s.pc (image s.pc)) :
    ∃ z k, Execution (cache D X y) q src F P s z k := by
  obtain ⟨z,k,e⟩ := uniform hd level rep full h live
  exact ⟨z,k,e P site⟩

/-- Prefix protection includes all old high cells, both external banks,
the variance and stride descriptors and the unallocated tail. -/
structure During (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (s x : State) (time extra : ℕ) : Prop where
  live : x.halted = false
  clock : x.time ≤ s.time + time
  peak : x.peak ≤ max s.peak (space s.mem + extra)
  size : space x.mem ≤ space s.mem + extra
  outside : SameOutside (writes d r c q.J F) s.mem x.mem
  frame : Frame (15*d+r) c F s.mem x.mem
  sentinel : x.mem 257 = s.mem 257
  bank : ∀ i, 140 ≤ i → i < 200 → i ≠ 155 → x.mem i = s.mem i
  packed : Packed C q.hk src F x.mem
  clean : Guest.Clean F s.mem → Guest.Clean (next (15*d+r) c F) x.mem

namespace Execution
variable (e : Execution C q src F P s z k)
include e

theorem physical :
    let E := writes d r c q.J F
    Runs (machineWindow C q F) text s.mem (budget C q) E (Result C q src F s.mem) ∧
    Steps (machineWindow C q F) text s.mem z.mem k ∧
    run P k s = PMF.pure z ∧ z.pc = s.pc+221 ∧ z.halted = false ∧
    PrefixIn text s.mem k E ∧ WritePrefix P s k E ∧ SameOutside E s.mem z.mem ∧
    (∃ states ops, GaussRAM.PriceTrace P s z k states ops ∧
      z.time = s.time + ∑ i ∈ Finset.range k, instructionCost (states i).mem (ops i)) ∧
    k ≤ budget C q ∧ z.time ≤ s.time + price C q F s.pc ∧
    ∀ more, run P (k+more) s = run P more z :=
  ⟨e.paid.runs e.paid.count e.result, e.paid.steps, e.paid.returned, e.paid.pc,
    e.paid.live, e.paid.written, e.paid.stores, e.paid.frame, e.paid.trace,
    e.paid.count, e.paid.cost, e.paid.resume⟩

theorem local_run : FlagImage.Local P s z (price C q F s.pc) :=
  ⟨⟨k,e.paid.count.trans (count_le_fee ..),e.paid.returned⟩,e.paid.cost,e.paid.live⟩

theorem zero_coins : TreeHead.Trace P s z k 0 (writes d r c q.J F) :=
  TreeHead.trace_of_run e.paid.returned e.paid.live e.paid.stores
    (MatrixDraw.Uses.of_steps clean e.paid.steps e.paid.start e.paid.atPC e.paid.returned)

theorem sparse :
    let extra := ShearRAM.extra (machineWindow C q F) (74+increment (15*d+r) c)
    z.peak ≤ max s.peak (space s.mem + extra) ∧
    ∀ i ≤ k, ∀ x ∈ (run P i s).support, space x.mem ≤ space s.mem + extra := by
  obtain ⟨_,_,tr,_⟩ := e.paid.trace
  exact ShearRAM.peak tr e.data e.paid.stores
    (inside e.zero e.result.packed.front) (writes_card e.zero)

/-- The same estimates hold for every prefix of the invocation, including
the live return. Only binary pointer widths occur in the polynomials. -/
theorem polynomial_bound (bound : Bounded C q.hk B) :
    let n := 15*d+r
    let T := polynomial n c q.J B F.size s.pc.size
    let S := spaceBudget n c q.J B F.size
    k ≤ fuel n c q.J (B+q.J+2) ∧ FlagImage.Local P s z T ∧
    z.peak ≤ max s.peak (space s.mem + S) ∧
    ∀ i ≤ k, ∀ x ∈ (run P i s).support, During C q src F s x T S := by
  intro n T S
  have width := bits_le (q := q) bound
  have cost : price C q F s.pc ≤ T := fee_le width
  have storage : ShearRAM.extra (machineWindow C q F) (74+increment n c) ≤ S :=
    extra_le width
  have clock := e.paid.cost.trans (Nat.add_le_add_left cost _)
  have peak := e.sparse.1.trans (max_le_max le_rfl (Nat.add_le_add_left storage _))
  refine ⟨e.paid.count.trans (fuel_mono width),
    ⟨⟨k,e.paid.count.trans ((count_le_fee ..).trans cost),e.paid.returned⟩,
      clock,e.paid.live⟩,peak,?_⟩
  intro i hi x hx
  obtain ⟨a,ha,tail⟩ := run_support_extend P s x hi hx
  rw [e.paid.returned, PMF.mem_support_pure_iff] at ha
  subst a
  obtain ⟨time,spaceMono⟩ := FasterSVP.RAM.run_mono P _ x z tail
  have outside := e.paid.during hi hx
  have high := e.result.packed.front
  have fr := frame e.zero high outside
  refine ⟨?_,time.trans clock,spaceMono.trans peak,
    (e.sparse.2 i hi x hx).trans (Nat.add_le_add_left storage _),outside,fr,
    fr.old 257 le_rfl high,fun a l h ne => fr.regs a (by omega) (by omega) (by omega) ne,
    e.result.packed.keep (fun a lo hi => (fr.old a lo hi).trans
      (e.result.frame.old a lo hi).symm),fr.clean⟩
  cases stop : x.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted _ _ _ stop, PMF.mem_support_pure_iff] at tail
    exact (Bool.false_ne_true (e.paid.live.symm.trans (tail ▸ stop))).elim

end Execution

#print axioms uniform
#print axioms placed
#print axioms Execution.physical
#print axioms Execution.local_run
#print axioms Execution.zero_coins
#print axioms Execution.sparse
#print axioms Execution.polynomial_bound

end CVPRelease.AuxRows
