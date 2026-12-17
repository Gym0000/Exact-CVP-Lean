import ExactCVP.ReleaseBatchSetupPrepare

/-! Final transfers from the physical prologue to the dynamic call loop. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : Memory} {W : Window}

structure Selector (x free m r n : ℕ) (s : Memory) : Prop where
  args : ScoreRAM.Args x free (a free m r n) m r s
  scores : s 218 = (score free m : ℤ)
  rounds : s 219 = (k n : ℤ)

structure Published (x free m r n l : ℕ) (s : Memory) : Prop
    extends Selector x free m r n s where
  left : s 125 = (k n : ℤ)
  ptr : s 126 = ((a free m r n + r*r : ℕ) : ℤ)
  first : s 51 = (F free m r n l : ℤ)
  second : s 52 = ((F free m r n l + r : ℕ) : ℤ)

theorem select_exact (reg : Registers x free m r n e s) (high : 258 ≤ free)
    (hx : x ≤ free) (cap : a free m r n ≤ W.hi) (zero : s 16 = 0)
    (base : s 17 = (a free m r n : ℤ)) :
    ∃ u, ExactRun W (block selectOps) s u 8 selectWrites ∧ Selector x free m r n u := by
  have wa : addressBits (a free m r n) ≤ (W.env 0).width := address_word cap
  unfold a score k at cap
  have wm : addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wx : addressBits x ≤ (W.env 0).width := address_word (i := x) (by omega)
  have wq : addressBits free ≤ (W.env 0).width := address_word (i := free) (by omega)
  have wt : bits 3 ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have safe : safeBlock W selectOps s := by
    simp [selectOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, reg.rows, reg.cols, reg.base, reg.next, reg.original,
      zero, base, wa, wm, wr, wn, wx, wq, wt]
    omega
  have wrs : writesIn selectWrites selectOps s := by
    simp [selectOps, selectWrites, writesIn, lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock selectOps safe wrs, ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩⟩ <;>
    simp [selectOps, evalBlock, lower, eval, Finsupp.update_apply, reg.rows, reg.cols,
      reg.base, reg.next, reg.original, zero, base, score, k]

theorem launch_exact (args : Selector x free m r n s) (high : 258 ≤ free)
    (cap : F free m r n l ≤ W.hi) (zero : s 16 = 0) (bank : s 220 = (F free m r n l : ℤ)) :
    ∃ u, ExactRun W (block launchOps) s u 5 launchWrites ∧ Published x free m r n l u := by
  have low : free + m + (r+k n) = a free m r n := (Nat.add_assoc ..).symm
  have endSq : a free m r n + r*r ≤ W.hi :=
    (square_end ..).trans ((Nat.le_add_right (fields free m r n) _).trans
      ((bank_ge free m r n l).trans cap))
  have wr : addressBits r ≤ (W.env 0).width := address_word (i := r) (by omega)
  have wa : addressBits (a free m r n) ≤ (W.env 0).width :=
    address_word (i := a free m r n) (by omega)
  have wk : addressBits (k n) ≤ (W.env 0).width := address_word (i := k n) (by omega)
  have wf : addressBits (F free m r n l) ≤ (W.env 0).width := address_word cap
  have ws : bits ((r : ℤ)*r) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W launchOps s := by
    simp [launchOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, args.rounds, args.args.cols, args.args.coeff, zero, bank,
      wr, wa, wk, wf, ws]
    omega
  have wrs : writesIn launchWrites launchOps s := by
    simp [launchOps, launchWrites, writesIn, lower, writeAddress]
  have path := ExactRun.ofBlock launchOps safe wrs
  refine ⟨_, path, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨⟨(path.frame 210 (by decide)).trans args.args.rows,
      (path.frame 211 (by decide)).trans args.args.cols,
      (path.frame 212 (by decide)).trans args.args.matrix,
      (path.frame 213 (by decide)).trans args.args.target,
      (path.frame 214 (by decide)).trans args.args.coeff⟩,
      (path.frame 218 (by decide)).trans args.scores, (path.frame 219 (by decide)).trans args.rounds⟩
  all_goals simp [launchOps, evalBlock, lower, eval, Finsupp.update_apply,
    args.rounds, args.args.cols, args.args.coeff, zero, bank]

theorem finish_exact (reg : Registers x free m r n e s) (high : 258 ≤ free) (hx : x ≤ free)
    (cap : F free m r n l ≤ W.hi)
    (desc : Issued.Descriptors (p free m r n) (a free m r n) r l 0 s) :
    ∃ u, ExactRun W finish s u 13 finishWrites ∧ Published x free m r n l u := by
  have endA : a free m r n ≤ p free m r n := by unfold p fields; omega
  obtain ⟨u,first,args⟩ := select_exact reg high hx (endA.trans ((bank_ge ..).trans cap))
    desc.factor desc.matrix
  obtain ⟨v,last,pub⟩ := launch_exact args high cap ((first.frame 16 (by decide)).trans desc.factor)
    ((first.frame 220 (by decide)).trans desc.bank)
  exact ⟨v, (first.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right),
    pub⟩

theorem mem_finish {i : ℕ} : i ∈ finishWrites ↔
    i = 51 ∨ i = 52 ∨ i = 125 ∨ i = 126 ∨ 210 ≤ i ∧ i ≤ 214 ∨ i = 218 ∨ i = 219 := by
  simp only [finishWrites, selectWrites, launchWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem desc_kept {b d : ℕ} (h : Issued.Descriptors b d r l 0 s)
    (fr : SameOutside finishWrites s u) : Issued.Descriptors b d r l 0 u :=
  ⟨⟨(fr _ (by decide)).trans h.wire, (fr _ (by decide)).trans h.len,
    (fr _ (by decide)).trans h.capacity, (fr _ (by decide)).trans h.one,
    (fr _ (by decide)).trans h.rank, (fr _ (by decide)).trans h.factor,
    (fr _ (by decide)).trans h.matrix⟩, (fr _ (by decide)).trans h.copy,
    (fr _ (by decide)).trans h.table, (fr _ (by decide)).trans h.bank⟩

#print axioms select_exact
#print axioms launch_exact
#print axioms finish_exact
#print axioms desc_kept

end CVPRelease.BatchSetup
