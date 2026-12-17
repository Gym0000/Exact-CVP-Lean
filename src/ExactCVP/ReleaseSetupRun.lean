import ExactCVP.ReleaseSetupWindow

/-!
# Fixed setup text and its RAM library contract

Four loops account for the entire input-dependent running time. In
execution order they compute the size of the ceiling predecessor, the
power of two, the size of the window predecessor and the size of the
attempt predecessor. All remaining instructions are straight-line.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open ScalarBounds (ratBits)

/-- A single closed fragment. It reads only the five ABI fields before
initializing its own registers and performs no indirect accesses. -/
def text : Text := .seq windowText (.seq budgetText (block modeOps))

theorem clean : coinFree (lowered text) = true := rfl

theorem text_size : (lowered text).size = 82 := rfl

/-- Instruction budget including all tests and both transfer instructions. -/
def tickBound (w p : ℕ) := 20 * w + 21 * p + 318

variable {W : Window} {m u : Memory} {q c : ℚ} {w p : ℕ}

private theorem finish_header (room : 256 < W.hi) (wide : wordBound w p ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (input : SamplingABI.Input m q c p) (cells : Cells m q c p)
    (tail : m 24 = (SamplingABI.T p : ℤ)) :
    Runs W (.seq budgetText (block modeOps)) m (14 * p + 238 + 9)
      (budgetWrites ∪ {20, 22, 230}) (fun v => SamplingABI.Header v q c p) := by
  apply (budget_run room wide hq hw hp input.precision cells.indexBits tail).seq
  intro v fr budget
  have next := input_frame input fr (by decide)
  have fit : w + 3 ≤ (W.env 0).width := by unfold wordBound at wide; omega
  apply (mode_run room fit hc next.cnum next.cden).result
  intro z last mode
  have both := frame_union_trans fr last
  exact ⟨input_frame next last (by decide), mode, (both 231 (by decide)).trans cells.lower,
    (both 232 (by decide)).trans cells.cells, (both 233 (by decide)).trans cells.indexBits,
    (last 234 (by decide)).trans budget.coinBits, (last 235 (by decide)).trans budget.cap,
    (last 236 (by decide)).trans budget.total⟩

/-- Library contract for any caller window with sufficient address and
data width. The postcondition is exactly the shared header. -/
theorem setup_run (room : 256 < W.hi) (wide : wordBound w p ≤ W.width)
    (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : SamplingABI.Input m q c p) :
    Runs W text m (tickBound w p) writes (fun v => SamplingABI.Header v q c p) := by
  have fit : wordBound w p ≤ (W.env 0).width := wide.trans (by simp [Window.env]; omega)
  have small : w + p + 5 ≤ (W.env 0).width := by unfold wordBound at fit; omega
  have path := (window_run room small hq hw hc hp input).seq fun _ fr hs =>
    finish_header room fit hq hw hc hp (input_frame input fr (by decide)) hs.1 hs.2
  exact path.mono (by decide) (by unfold tickBound; omega) (fun _ _ h => h)

/-- Direct projections of the caller frame. Register 225 is an arbitrary
integer and the complete protected bank, including the two words, survives. -/
theorem preserved (fr : SameOutside writes m u) :
    (∀ i, 220 ≤ i → i ≤ 225 → u i = m i) ∧ u 225 = m 225 ∧
    (∀ i, 240 ≤ i → i ≤ 255 → u i = m i) ∧ (∀ i, 257 ≤ i → u i = m i) := by
  refine ⟨fun i h₁ h₂ => fr i ?_, fr 225 (by decide), fun i h₁ h₂ => fr i ?_,
    fun i h₁ => fr i ?_⟩ <;> rw [mem_writes] <;> omega

/-- The write set is a subset of the caller's designated clobber set. -/
theorem allowed_writes :
    writes ⊆ rg 20 80 ∪ rg 200 16 ∪ rg 230 10 ∪ {256} := by
  intro i hi
  rw [mem_writes] at hi
  simp only [Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

end CVPRelease.Setup
