import ExactCVP.ReleasePickScanSchedule

/-! # The two scan schedules on a single host timeline -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Algorithm (run_add)
open ExpLoop (Exact)
variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {P : Program} {entry z : State} {fuel ticks L : ℕ}

/-- The gap code takes two instructions for a positive difference
and five otherwise, including the reset to zero. -/
def gapSteps (lo hi : ℕ) : ℕ := if lo < hi then 2 else 5

theorem gap_path (room : 256 < W.hi) (top : m ≤ W.hi) (lo hi : Fin (m+1))
    (left : u 33 = (lo.val : ℤ)) (right : u 20 = (hi.val : ℤ)) :
    ∃ v, Steps W gapText u v (gapSteps lo.val hi.val) := by
  have wh : bits (u 20) ≤ (W.env 0).width := by
    rw [right]
    exact address_word ((Nat.le_of_lt_succ hi.isLt).trans top)
  have wl : bits (u 33) ≤ (W.env 0).width := by
    rw [left]
    exact address_word ((Nat.le_of_lt_succ lo.isLt).trans top)
  have diff := Build.sub_run (m := u) r[34] r[20] r[33] room (E := gapWrites)
    (by decide) wh wl
  let v := u.update 34 (u 20 - u 33)
  have val : v 34 = (hi.val : ℤ) - lo.val := by simp [v, right, left]
  have wd : bits (v 34) ≤ (W.env 0).width :=
    (Nat.size_le_size (show (v 34).natAbs ≤ m by omega)).trans (CenterRAM.addrWord top)
  unfold gapSteps
  split
  · have tr := (Build.Trace.skip W gapWrites v).ifPos (r := r[34])
      (b := .atom (.const r[34] 0)) (show 0 < v 34 by omega) room wd
    exact ⟨_, diff.steps.seq tr.steps⟩
  · have tr := (Build.const_run (m := v) r[34] 0 room (E := gapWrites)
      (by decide) (Nat.zero_le _)).ifNonpos (r := r[34]) (a := .skip)
        (show ¬0 < v 34 by omega) room wd (by decide)
    exact ⟨_, diff.steps.seq tr.steps⟩

def pairSteps (lo hi : Fin (m+1)) :=
  6 + (scanSteps lo + (5 + (scanSteps hi + gapSteps lo.val hi.val)))

/-- At offsets 6 and 37 the *same* scan is entered on the same strided
view, with the low and high arguments respectively. -/
structure PairSchedule (P : Program) (entry : State) (a : Fin m → Fraction) (d : Arrays)
    (p : Fraction) (n i : ℕ) (lo hi : Fin (m+1)) : Prop where
  first : Schedule P entry 6 (entry.pc+6) a d 1 (lower p n i) lo
  second : Schedule P entry (6+scanSteps lo+5) (entry.pc+37) a d n (upper p n i) hi
  subtract : ∃ v, run P (6+scanSteps lo+5+scanSteps hi) entry = PMF.pure v ∧
    v.pc = entry.pc+63 ∧ v.halted = false ∧ P[v.pc]? = some (.sub 34 20 33) ∧
    v.mem 33 = (lo.val : ℤ) ∧ v.mem 20 = (hi.val : ℤ)

theorem pair_schedule (l : Layout W d m (pairWidth H)) (fit : pairBits a p n i ≤ H)
    (sep : Apart d m pairWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : PairInput a d p n i entry.mem) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered pair) entry.pc))
    (path : Steps W pair entry.mem u fuel) :
    let lo := Pick.lowerCut xs s n i
    let hi := Pick.upperCut xs s n i
    fuel = pairSteps lo hi ∧ PairSchedule P entry a d p n i lo hi := by
  intro lo hi
  obtain ⟨lf, hf⟩ := thresholds_fit fit
  have ls : Layout W d m (scanWidth (9*H)) := l
  have apart := sep.sub subset_pair
  obtain ⟨o, beginPath, ⟨low, f4⟩, f, _⟩ := exact_block rfl (lower_run l fit sep h)
  obtain ⟨q, lowPath, cut, g, _⟩ := scan_exact ls lf apart hx (hs.lower n i) low
  have qh := h.frame sep (f.trans (g.mono subset_pair))
  obtain ⟨w, midPath, ⟨high, saved⟩, _, _⟩ := exact_block rfl (upper_run l fit sep qh lo
    cut.index ((g 31 (by decide)).trans low.sn) ((g 35 (by decide)).trans f4))
  obtain ⟨v, highPath, last, k, _⟩ := scan_exact ls hf apart hx (hs.upper n i) high
  have left := (k 33 (by decide)).trans saved
  obtain ⟨_, tail⟩ := gap_path l.room l.len lo hi left last.index
  refine ⟨Attempt.steps_unique path
    (beginPath.seq (lowPath.seq (midPath.seq (highPath.seq tail)))), ?_⟩
  obtain ⟨s₁, m₁, pc₁, awake₁, go₁⟩ := beginPath entry rfl
  obtain ⟨s₂, m₂, pc₂, awake₂, go₂⟩ := lowPath s₁ m₁
  obtain ⟨s₃, m₃, pc₃, awake₃, go₃⟩ := midPath s₂ m₂
  obtain ⟨s₄, m₄, pc₄, awake₄, go₄⟩ := highPath s₃ m₃
  have pos₁ : s₁.pc = entry.pc+6 := pc₁
  have pos₃ : s₃.pc = entry.pc+37 := by rw [pc₃, pc₂, pc₁]; rfl
  have pos₄ : s₄.pc = entry.pc+63 := by rw [pc₄, pos₃]; rfl
  have code₁ : At P s₁.pc (fragment ctl (lowered scan) s₁.pc) := by
    rw [pos₁]
    exact code.second.first
  have code₂ : At P s₂.pc (fragment ctl (lowered (block upperOps)) s₂.pc) := by
    rw [pc₂, pos₁]
    exact code.second.second.first
  have code₃ : At P s₃.pc (fragment ctl (lowered scan) s₃.pc) := by
    rw [pos₃]
    exact code.second.second.second.first
  have start : run P 6 entry = PMF.pure s₁ := (go₁ P live code.first _ le_rfl).run
  have first : run P (scanSteps lo) s₁ = PMF.pure s₂ :=
    (go₂ P (awake₁ live) code₁ _ le_rfl).run
  have mid : run P 5 s₂ = PMF.pure s₃ := (go₃ P (awake₂ (awake₁ live)) code₂ _ le_rfl).run
  have toHigh : run P (6+scanSteps lo+5) entry = PMF.pure s₃ := by
    rw [run_add, run_add, start, PMF.pure_bind, first, PMF.pure_bind, mid]
  have awake := awake₃ (awake₂ (awake₁ live))
  have second : run P (scanSteps hi) s₃ = PMF.pure s₄ := (go₄ P awake code₃ _ le_rfl).run
  refine ⟨?_, ?_, s₄, ?_, pos₄, awake₄ awake, ?_, ?_, ?_⟩
  · rw [← pos₁]
    exact (schedule ls lf apart hx (hs.lower n i) (m₁.symm ▸ low) (awake₁ live) code₁).prepend start
  · rw [← pos₃]
    exact (schedule ls hf apart hx (hs.upper n i) (m₃.symm ▸ high) awake code₃).prepend toHigh
  · rw [run_add, toHigh, PMF.pure_bind, second]
  · rw [pos₄]
    exact code 63 (by change 63 < 68; decide)
  · rw [m₄]
    exact left
  · rw [m₄]
    exact last.index

#print axioms pairSteps
#print axioms pair_schedule

end CVPRelease.PickScan
