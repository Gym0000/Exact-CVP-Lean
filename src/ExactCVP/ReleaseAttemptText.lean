import ExactCVP.ReleaseSamplingABI
import ExactCVP.ReleaseGaussRAM

/-!
# One scalar attempt in the register machine

The two branch guards use signed differences of nonnegative integers.
The candidate stays in 243 throughout the call, including the cutoff path.
Only status is significant for a rejection.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open RSA.Machine.Primitives

def gateOps : Ops := [.sub r[20] r[232] r[240]]

/-- Compute the candidate and the two scaled squared distances. -/
def squareOps : Ops :=
  [.add r[243] r[231] r[240],
   .mul r[211] r[243] r[223], .sub r[211] r[211] r[222], .mul r[211] r[211] r[211],
   .mul r[212] r[230] r[223], .sub r[212] r[212] r[222], .mul r[212] r[212] r[212]]

/-- Form the unreduced ratio and copy the coin precision through a literal zero. -/
def ratioOps : Ops :=
  [.sub r[211] r[211] r[212], .mul r[211] r[211] r[221],
   .mul r[212] r[223] r[223], .mul r[212] r[212] r[220],
   .const r[210] 0, .add r[210] r[234] r[210]]

def prepareText : Text := .seq (block squareOps) (block ratioOps)
def compareOps : Ops := [.sub r[21] r[20] r[241]]
def rejectText : Text := block [.const r[242] 0]
def acceptText : Text := block [.const r[242] 1]

def finishText : Text :=
  .seq (block compareOps) (.ifPos r[21] acceptText rejectText)

def validText : Text := .seq prepareText (.seq GaussRAM.text finishText)

/-- A nonpositive count minus index skips the entire computation of the ticket. -/
def text : Text := .seq (block gateOps) (.ifPos r[20] validText rejectText)

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 135 := rfl

/-- The 19 destinations of the Gaussian code and five interface registers. -/
def writes : Finset ℕ := GaussRAM.writes ∪ rg 210 3 ∪ rg 242 2

@[simp] theorem mem_writes {a : ℕ} :
    a ∈ writes ↔ a = 256 ∨ (20 ≤ a ∧ a < 32) ∨ (47 ≤ a ∧ a < 49) ∨
      (200 ≤ a ∧ a < 204) ∨ (210 ≤ a ∧ a < 213) ∨ (242 ≤ a ∧ a < 244) := by
  simp only [writes, Finset.mem_union, GaussRAM.mem_writes, mem_rg]
  omega

/-- Inclusion in the scratch region reserved by the sampler. -/
theorem writes_allowed :
    writes ⊆ insert 256 (rg 20 80 ∪ rg 200 4 ∪ rg 210 3 ∪ rg 242 2) := by
  intro a ha
  rw [mem_writes] at ha
  simp only [Finset.mem_insert, Finset.mem_union, mem_rg]
  omega

theorem gauss_subset : GaussRAM.writes ⊆ writes :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem control_mem : ctl ∈ writes := gauss_subset GaussRAM.control_mem

theorem writes_card : writes.card = 24 := by decide

variable {m n : Memory} {q c : ℚ} {p i u : ℕ}

theorem header_frame (a : Header m q c p) (fr : SameOutside writes m n) :
    Header n q c p :=
  ⟨⟨(fr 220 (by simp)).trans a.qnum, (fr 221 (by simp)).trans a.qden,
    (fr 222 (by simp)).trans a.cnum, (fr 223 (by simp)).trans a.cden,
    (fr 224 (by simp)).trans a.precision⟩,
    (fr 230 (by simp)).trans a.mode, (fr 231 (by simp)).trans a.lower,
    (fr 232 (by simp)).trans a.cells, (fr 233 (by simp)).trans a.indexBits,
    (fr 234 (by simp)).trans a.coinBits, (fr 235 (by simp)).trans a.attempts,
    (fr 236 (by simp)).trans a.total⟩

theorem words_frame (a : Words m i u) (fr : SameOutside writes m n) : Words n i u :=
  ⟨(fr 240 (by simp)).trans a.index, (fr 241 (by simp)).trans a.coin⟩

/-- Cell 256 is the machine's control register. -/
theorem protected_cells (fr : SameOutside writes m n) (a : ℕ)
    (ha : (204 ≤ a ∧ a < 210) ∨ (213 ≤ a ∧ a < 242) ∨ (244 ≤ a ∧ a ≠ 256)) :
    n a = m a :=
  fr a (by rw [mem_writes]; omega)

/-- The valid path pays for both tests, thirteen setup instructions,
the entire coin call and up to five instructions for the final decision. -/
def ticks (p : ℕ) := 603*p + 7983

theorem ticks_linear (p : ℕ) : ticks p ≤ 7983*(p+1) := by unfold ticks; omega

end CVPRelease.Attempt
