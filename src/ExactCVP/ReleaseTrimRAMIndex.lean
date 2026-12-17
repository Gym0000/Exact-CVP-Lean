import ExactCVP.ReleaseTrimRAMScan

/-! Direct, signed comparison against the physically doubled budget. -/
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

/-- The unchecked prefix remains available for inspection. The checked
length is authoritative, including after a rejection. -/
structure Indexed (c : Params) (f : Fin u → ℤ) (s : Memory) : Prop where
  ready : Ready c f s
  count : s 41 = ((selected c f).length : ℤ)
  raw : IDsAt s c.ids (survivors c f)
  ids : IDsAt s c.ids (selected c f)
  diff : s 46 = ((survivors c f).length : ℤ) - ((2^c.exp : ℕ) : ℤ)
  control : s ctl = 1

theorem cut_exact (l : Layout W c u w) (h : Cursor c f 0 (survivors c f) s)
    (control : s ctl = 1) :
    ∃ y, ExactRun W cutText s y (cutTicks c (survivors c f).length) scanRegs ∧ Indexed c f y := by
  let v := (survivors c f).length
  have hi := l.room
  have le : v ≤ u := seen_le c f u
  have count : s 41 = (v : ℤ) := h.count
  have cap := h.ready.cap
  have wc : BudgetGate.Word W v := address_word (le.trans l.count)
  have wp : BudgetGate.Word W (2^c.exp) := l.budget.pow (by omega)
  have wc' : bits (s 41) ≤ (W.env 0).width := by rw [count]; exact wc
  have wp' : bits (s 22) ≤ (W.env 0).width := by rw [cap]; exact wp
  let os : Ops := [.sub r[46] r[41] r[22]]
  have safe : safeBlock W os s := by
    simp [os, safeBlock, safeOp, lower, Op.instruction, memoryAddresses, operands, wc', wp']
    omega
  have writes : writesIn scanRegs os s := by
    simp [os, writesIn, lower, Op.writeAddress, mem_scanRegs]
  let m := evalBlock os s
  have path : ExactRun W (block os) s m 1 scanRegs := ExactRun.ofBlock _ safe writes
  have sub : m 46 = (v : ℤ) - ((2^c.exp : ℕ) : ℤ) := by
    simp [m, os, evalBlock, lower, Op.eval, Finsupp.update_apply, count, cap]
  have wide : bits (m 46) ≤ (W.env 0).width := by rw [sub]; exact wc.diff wp
  by_cases ok : v ≤ 2^c.exp
  · have off : ¬0 < m 46 := by omega
    have tail := branch_off (r := r[46]) (a := block [.const r[41] 0]) off l.room wide
      (by decide) (skip_exact W m scanRegs)
    have full := path.seq tail
    have eq : selected c f = survivors c f := ite_eq_left ok
    rw [cutTicks, ite_eq_left ok]
    have raw := h.data.keep l.idsHigh full.frame
    refine ⟨_, full, h.ready.keep l (full.frame.mono Finset.subset_union_left),
      ?_, raw, eq.symm ▸ raw, ?_, by simp⟩
    · rw [eq]
      simp [m, os, evalBlock, lower, Op.eval, Finsupp.update_apply, show ctl = 256 from rfl, h.count]
    · simpa only [show ctl = 256 from rfl, Finsupp.update_apply, ite_eq_right (by decide : 46 ≠ 256)]
        using sub
  · have on : 0 < m 46 := by omega
    have tail := branch_on (r := r[46]) (b := .skip) on l.room wide
      (zero_exact (r := r[41]) l.room (by decide : 41 ∈ scanRegs))
    have full := path.seq tail
    have eq : selected c f = [] := ite_eq_right ok
    rw [cutTicks, ite_eq_right ok]
    refine ⟨_, full, h.ready.keep l (full.frame.mono Finset.subset_union_left),
      by simp [eq], h.data.keep l.idsHigh full.frame, by simp [eq, IDsAt], ?_, ?_⟩
    · simp [Finsupp.update_apply, sub, v]
    · have ctl_eq : ctl = 256 := rfl
      simp [m, os, evalBlock, lower, Op.eval, Finsupp.update_apply, ctl_eq] at control ⊢
      exact control

def filterTicks (c : Params) (f : Fin u → ℤ) := indexTicks c u (survivors c f).length

theorem index_exact (l : Layout W c u w) (h : Input c f s) (fit : Bounds c f w) :
    ∃ y, ExactRun W indexText s y (filterTicks c f) (indexWrites c u) ∧ Indexed c f y := by
  obtain ⟨_, a, low, power, ready⟩ := prepare_exact l h fit
  obtain ⟨b, scan, filled, control⟩ := scan_exact l fit ready
  obtain ⟨y, cut, done⟩ := cut_exact l filled control
  have sub : scanRegs ⊆ indexWrites c u := Finset.Subset.trans Finset.subset_union_left scan_subset
  exact ⟨y, low.seq (power.seq ((scan.enlarge scan_subset).seq (cut.enlarge sub))), done⟩

theorem index_contract (l : Layout W c u w) (h : Input c f s) (fit : Bounds c f w) :
    Runs W indexText s (filterTicks c f) (indexWrites c u) (fun y =>
      Indexed c f y ∧ SameOutside (indexWrites c u) s y) ∧
    PrefixIn indexText s (filterTicks c f) (indexWrites c u) ∧
    (selected c f).Pairwise (· < ·) := by
  obtain ⟨y, path, done⟩ := index_exact l h fit
  exact ⟨path.runs ⟨done, path.frame⟩, path.writes, chronological c f⟩

#print axioms index_contract
end CVPRelease.TrimRAM
