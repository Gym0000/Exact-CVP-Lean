import ExactCVP.ReleaseTrimRAMRead

/-! The two comparison outcomes take the same number of ticks. A taken
branch extends the ID array by one physical store to its first unused cell. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

open RSA.Machine.Primitives
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

theorem emit_exact (l : Layout W c u w) {i : Fin u} (h : Read c f k i s) :
    ∃ y, ExactRun W (block emitOps) s y 2 {41, c.ids + (seen c f i.val).length} ∧
      Cursor c f k (seen c f i.val ++ [i]) y := by
  let is := seen c f i.val
  have old := h.cursor
  have len : is.length < u := (seen_le ..).trans_lt i.isLt
  have hi := l.idsEnd
  have lo := l.idsHigh
  have addr : c.ids + is.length < W.hi := by omega
  have ptr : s 45 = ((c.ids+is.length : ℕ) : ℤ) := h.slot
  have cnt : s 41 = (is.length : ℤ) := old.count
  have wi : bits (s 43) ≤ (W.env 0).width := by rw [h.id]; exact address_word (by omega)
  have wa : bits (s 45) ≤ (W.env 0).width := by rw [ptr]; exact address_word addr.le
  have wc : bits (s 41) ≤ (W.env 0).width := by rw [cnt]; exact address_word (by omega)
  have wo : bits (s 20) ≤ (W.env 0).width := by rw [old.ready.one]; exact l.one
  have eff : (s 45).toNat = c.ids + is.length := by rw [ptr]; omega
  have ne20 : 20 ≠ c.ids + is.length := by omega
  have ne41 : 41 ≠ c.ids + is.length := by omega
  have safe : safeBlock W emitOps s := by
    simp [emitOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, eff, ne20, ne41, wi, wa, wc, wo]
    omega
  have writes : writesIn {41, c.ids+is.length} emitOps s := by
    simp [emitOps, writesIn, lower, Op.writeAddress, eff]
  have path := ExactRun.ofBlock _ safe writes
  have sub : ({41, c.ids+is.length} : Finset ℕ) ⊆ scanWrites c u := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_scanWrites]
    omega
  have prior : IDsAt (evalBlock emitOps s) c.ids is := by
    intro j hj
    exact (path.frame (c.ids+j) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (old.data j hj)
  have fresh : evalBlock emitOps s (c.ids+is.length) = (i.val : ℤ) := by
    simp [emitOps, evalBlock, lower, Op.eval, Finsupp.update_apply, eff, ne41.symm, h.id]
  refine ⟨_, path, old.ready.keep l (path.frame.mono sub),
    (path.frame 40 (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans old.rem,
    ?_, (path.frame 42 (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans old.rhs,
    prior.append fresh⟩
  change evalBlock emitOps s 41 = ((is ++ [i]).length : ℤ)
  simp [emitOps, evalBlock, lower, Op.eval, Finsupp.update_apply, eff, ne20, ne41, cnt, old.ready.one]

theorem choose_exact (l : Layout W c u w) (fit : Bounds c f w) {i : Fin u}
    (h : Read c f k i s) :
    ∃ y, ExactRun W emitText s y 3 (scanWrites c u) ∧ Cursor c f k (seen c f (i.val+1)) y := by
  have wide : bits (s 44) ≤ (W.env 0).width := by
    rw [h.slack]
    exact (fit.test i).trans (by have := l.words; omega)
  have test : 0 < s 44 ↔ accept c f i = true := by
    rw [h.slack, accept, decide_eq_true_eq]
    omega
  rw [seen_step]
  by_cases ok : accept c f i = true
  · rw [ite_eq_left ok]
    obtain ⟨y, path, result⟩ := emit_exact l h
    have sub : ({41, c.ids + (seen c f i.val).length} : Finset ℕ) ⊆ scanWrites c u := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      have := seen_le c f i.val
      rw [mem_scanWrites]
      omega
    exact ⟨y, branch_on (r := r[44]) (test.mpr ok) l.room wide (path.enlarge sub), result⟩
  · rw [ite_eq_right ok, List.append_nil]
    have ctrl : ctl ∈ scanWrites c u := Finset.mem_union_left _ (by decide : ctl ∈ scanRegs)
    exact ⟨_, branch_off (r := r[44]) (mt test.mp ok) l.room wide ctrl
      (skip_exact W s _), h.cursor.control l⟩

theorem scan_step (l : Layout W c u w) (fit : Bounds c f w) (hk : k < u)
    (h : Scanning c f (k+1) s) :
    ∃ y, ExactRun W scanBody s y 12 (scanWrites c u) ∧ Scanning c f k y := by
  let i : Fin u := ⟨u-(k+1), by omega⟩
  have idx : i.val + (k+1) = u := by dsimp [i]; omega
  obtain ⟨a, read, mid⟩ := read_exact l fit h i idx
  obtain ⟨y, choose, result⟩ := choose_exact l fit mid
  rw [show i.val+1 = u-k by omega] at result
  exact ⟨y, (read.enlarge Finset.subset_union_left).seq choose, result⟩

/-- Before the cutoff the count is the full number of successes, even
when the budget is much smaller than the score array. -/
theorem scan_exact (l : Layout W c u w) (fit : Bounds c f w) (h : Ready c f s) :
    ∃ y, ExactRun W scanText s y (scanTicks u) (scanWrites c u) ∧
      Cursor c f 0 (survivors c f) y ∧ y ctl = 1 := by
  obtain ⟨a, start, inv⟩ := start_exact l h fit
  have ctrl : ctl ∈ scanWrites c u := Finset.mem_union_left _ (by decide : ctl ∈ scanRegs)
  obtain ⟨y, path, done, control⟩ := ExactRun.countdown (r := r[40]) (b := scanBody)
    (I := Scanning c f) (ticks := 12) l.room ctrl l.count
    (fun _ _ v => Cursor.rem v) (fun _ _ v => Cursor.control v l)
    (fun _ _ lt v => scan_step l fit lt v) inv
  exact ⟨y, (start.enlarge Finset.subset_union_left).seq path, done, control⟩

#print axioms emit_exact
#print axioms scan_exact
end CVPRelease.TrimRAM
