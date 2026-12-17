import ExactCVP.ReleaseGroupLoadHandoff

/-! # Arbitrary placement, priced returns, and the actual pipeline call -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

structure Returned (b : Bases) (j : ℕ) (raw : List (Pair n)) (d : Coeff n)
    (C : Cleared m n) (A : IntTable u n) (h : Coeff n) (p : Pairs raw.length u)
    (P : Program) (t q : State) (k : ℕ) : Prop extends
    DistinctRows.Placed (window b raw d C A h p) (t.pc+779) groupLoad P t q k
      (ticks (mids C A h (sliceIDs raw d p)) (deltas C A (sliceIDs raw d p)))
      (writes b raw.length (mids C A h (sliceIDs raw d p)) (deltas C A (sliceIDs raw d p))) where
  visit : Visit (window b raw d C A h p) b j raw d C A h p t.mem q.mem k
  returnPC : q.pc = t.pc+779
  priced : q.time ≤ t.time + OnlineLimit.preparation raw (fee b C A h p t.pc) d
  saved : ∀ i ≤ k, ∀ y ∈ (run P i t).support,
    Preserved b raw.length (mids C A h (sliceIDs raw d p)) (deltas C A (sliceIDs raw d p))
      t.mem y.mem ∧ Entry b j raw C A h p y.mem

theorem placed (a : Entry b j raw C A h p t.mem) (hj : j < (chosen raw).length)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    ∃ q k, Returned b j raw (chosen raw)[j] C A h p P t q k := by
  let d := (chosen raw)[j]
  obtain ⟨z, k, tr⟩ := exact_run a hj
  obtain ⟨q, pc, running, out, span, time, pre, fr⟩ := tr.path.placed
    (post := fun s => Visit (window b raw d C A h p) b j raw d C A h p t.mem s k)
    tr P t rfl live code (t.pc+779) le_rfl
  refine ⟨q, k, ⟨tr.bound, span.run, pc, running, span, time,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ tr.bound) _),
    out.path.frame, tr.path.writes, pre, fr⟩, out, pc,
    time.trans (Nat.add_le_add_left (visit_price tr t.pc) _), ?_⟩
  intro i hi y hy
  have saved := preserved a.high.space (GroupSlice.positions_le raw d) (fr i hi y hy)
  exact ⟨saved, a.keep saved⟩

theorem Returned.cost (o : Returned b j raw d C A h p P t q k) {L : ℕ} (le : t.pc ≤ L) :
    q.time ≤ t.time + ((selectPairs raw d).length+1)*polynomial m (sourceWidth C A h p)
      (addressBits (max b.F L)) :=
  o.priced.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (fee_mono (b := b) (C := C) (A := A) (h := h) (ids := p) le)) _)

/-- Host memory, PC and time at the real cut. The second run ends in the
very state returned by the composite. -/
theorem Returned.pipeline (o : Returned b j raw d C A h p P t q k)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let B := b.slice raw.length m
    let F := b.work raw.length m
    let ids := sliceIDs raw d p
    let X := mids C A h ids
    let Y := deltas C A ids
    let U := window b raw d C A h p
    ∃ y l, k = 15+l ∧ run P 15 t = PMF.pure y ∧ y.pc = t.pc+15 ∧ y.halted = false ∧
      At P y.pc (DualDedup.pipelineProgram y.pc) ∧ Entry b j raw C A h p y.mem ∧
      GroupSlice.Args B raw.length m j y.mem ∧ y.mem 234 = (F : ℤ) ∧
      run P l y = PMF.pure q ∧ q.pc = y.pc+764 ∧
      Runs U DualDedup.pipeline y.mem l (pipelineWrites B F X Y)
        (fun z => z = q.mem ∧ DualDedup.Extracted U B F j raw d C A h p y.mem z) ∧
      PrefixIn DualDedup.pipeline y.mem l (pipelineWrites B F X Y) ∧
      SameOutside (pipelineWrites B F X Y) y.mem q.mem ∧ l ≤ pipelineTicks X Y := by
  obtain ⟨v, l, eq, load, args, free, tail, cap, done⟩ := o.visit.split
  obtain ⟨y, mem, pc, running, start, next⟩ :=
    DualDedup.cut (c := DualDedup.pipeline) load rfl live code
  have stop := o.path
  rw [eq, LinftySVP.Algorithm.run_add, start, PMF.pure_bind] at stop
  have e := (o.saved 15 (by omega) y (by rw [start]; simp)).2
  change y.pc = t.pc+15 at pc
  have ret := o.returnPC
  refine ⟨y, l, eq, start, pc, running, next, e, ?_, ?_, stop, by omega, ?_⟩
  · rw [mem]; exact args
  · rw [mem]; exact free
  · rw [mem]
    exact ⟨tail.runs ⟨rfl, done⟩, tail.writes, tail.frame, cap⟩

/-- A second visit in a possibly different host. No relation on the new
scratch, previous outputs, or free suffix is used. -/
theorem Returned.reenter (o : Returned b j raw d C A h p P t q k)
    {P' : Program} {t' : State} (hj : i < (chosen raw).length)
    (prior : ∀ x, 256 < x → x < b.F → t'.mem x = q.mem x)
    (low : ∀ x, 165 ≤ x → x ≤ 173 → x ≠ 172 → t'.mem x = q.mem x)
    (idx : t'.mem 172 = (i : ℤ))
    (live : t'.halted = false) (code : At P' t'.pc (program t'.pc)) :
    ∃ q' k', Returned b i raw (chosen raw)[i] C A h p P' t' q' k' :=
  placed (o.visit.entry.changeIndex prior low idx) hj live code

#print axioms placed
#print axioms Returned.cost
#print axioms Returned.pipeline
#print axioms Returned.reenter

end CVPRelease.GroupLoad
