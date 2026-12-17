import ExactCVP.ReleaseClipRAMWords
import ExactCVP.ReleaseClipRAMBatch

/-! # Sparse space and peak for arbitrary incoming memory and clocks -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
variable {l k : ℕ} {Z : IntTable l n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
open LinftySVP.Algorithm (run_add)
variable {len cap j : ℕ} {E : Finset ℕ} {log : Log}

def extra (W : Window) (L slots : ℕ) :=
  slots * (addressBits W.hi + (2*(W.env L).width+1) + 1)

theorem Returned.space_at (ret : Returned W L P x b len k cap E log)
    (vals : ∀ a ∈ log, transferFits (W.env L).width a) (addr : ∀ a ∈ E, a ≤ W.hi)
    (hj : j ≤ k) {c : State} (hc : c ∈ (run P j x).support) :
    LinftySVP.Algorithm.space c.mem ≤ LinftySVP.Algorithm.space x.mem + extra W L E.card :=
  DenomRAM.space_frame (ret.frame j hj c hc) addr (ret.words_at vals hj hc)

theorem Returned.peak_at (ret : Returned W L P x b len k cap E log)
    (vals : ∀ a ∈ log, transferFits (W.env L).width a) (addr : ∀ a ∈ E, a ≤ W.hi)
    (hj : j ≤ k) {c : State} (hc : c ∈ (run P j x).support) :
    c.peak ≤ max x.peak (LinftySVP.Algorithm.space x.mem + extra W L E.card) := by
  induction j generalizing c with
  | zero =>
    obtain rfl : c = x := (PMF.mem_support_pure_iff _ _).mp hc
    exact le_max_left ..
  | succ j ih =>
    have sp := ret.space_at vals addr hj hc
    rw [run_add] at hc
    obtain ⟨a, ha, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc
    rw [LinftySVP.Algorithm.run_one] at hc
    exact (DenomRAM.step_peak hc).trans
      (max_le (ih (Nat.le_of_succ_le hj) ha) (sp.trans (le_max_right ..)))

theorem zero_fits (r n w : ℕ) : ∀ a ∈ zeroLog r n, transferFits w a := by
  rw [zeroLog, List.forall_mem_append]
  refine ⟨by simp [transferFits], Edge.loopLog_all trivial ?_ _ _⟩
  intro i
  simp [storeLog, transferFits]
  exact Nat.zero_le _

theorem setup_fits (q m u w : ℕ) : ∀ a ∈ setupLog q m u, transferFits w a := by
  rw [setupLog, List.forall_mem_append, List.forall_mem_append, powerLog, List.forall_mem_append]
  exact ⟨zero_fits _ _ _, ⟨by simp [transferFits], Edge.loopLog_all trivial
    (fun _ => by simp [transferFits]) _ _⟩, by simp [transferFits]⟩

theorem apply_fits (p q r : ℕ) (hx : FitsTable w X) (hz : Fits w z) (keep : Bool) :
    ∀ a ∈ applyLog p q r X z keep, transferFits w a := by
  rw [applyLog, List.forall_mem_append, ScoreRAM.scoreLog, List.forall_mem_append,
    List.forall_mem_append]
  refine ⟨⟨by simp [transferFits], ScoreRAM.coreLog_all trivial (fun i j => hx i j)
    (fun _ => Nat.zero_le _) (fun i => hz i)⟩, by simp [transferFits], ?_⟩
  unfold branchLog
  split
  · simp [transferFits]
  · rw [List.forall_mem_append]
    exact ⟨by simp [transferFits], zero_fits _ _ _⟩

theorem clip_fits (p q r u : ℕ) (hx : FitsTable w X) (hz : Fits w z) (keep : Bool) :
    ∀ a ∈ clipLog p q r u X z keep, transferFits w a := by
  rw [clipLog, List.forall_mem_append]
  exact ⟨setup_fits _ _ _ _, apply_fits p q r hx hz keep⟩

theorem batch_fits (p q r u : ℕ) (A : Spec.Basis m n) (hx : FitsTable w X) (hz : FitsTable w Z) :
    ∀ a ∈ batchLog p q r u A X Z, transferFits w a := by
  rw [batchLog, List.forall_mem_append, List.forall_mem_append]
  refine ⟨setup_fits _ _ _ _, by simp [transferFits], Edge.loopLog_all trivial ?_ _ _⟩
  intro i
  rw [rowLog, List.forall_mem_append]
  exact ⟨by simp [transferFits], apply_fits _ _ _ hx (hz i) _⟩

/-- Every changed word and the sparse peak are bounded at every tick.
Stale and untouched cells are allowed to exceed the chosen width. -/
def SpaceBound (W : Window) (L : ℕ) (P : Program) (x : State) (k slots : ℕ) : Prop :=
  ∀ j ≤ k, ∀ c ∈ (run P j x).support,
    (∀ i, c.mem i = x.mem i ∨ bits (c.mem i) ≤ 2*(W.env L).width+1) ∧
    LinftySVP.Algorithm.space c.mem ≤ LinftySVP.Algorithm.space x.mem + extra W L slots ∧
    c.peak ≤ max x.peak (LinftySVP.Algorithm.space x.mem + extra W L slots)

theorem Returned.space_bound {slots : ℕ} (ret : Returned W L P x b len k cap E log)
    (vals : ∀ a ∈ log, transferFits (W.env L).width a) (addr : ∀ a ∈ E, a ≤ W.hi)
    (count : E.card ≤ slots) : SpaceBound W L P x k slots := by
  have le : extra W L E.card ≤ extra W L slots := Nat.mul_le_mul_right _ count
  intro j hj c hc
  exact ⟨ret.words_at vals hj hc, (ret.space_at vals addr hj hc).trans (Nat.add_le_add_left le _),
    (ret.peak_at vals addr hj hc).trans (max_le_max le_rfl (Nat.add_le_add_left le _))⟩

theorem clip_space (lay : Layout W p q r m n) (hx : FitsTable w X) (hz : Fits w z)
    (wide : width w m n u ≤ (W.env 0).width) {keep : Bool}
    (ret : Returned W L P x b 73 k cap (writes q r m n) (clipLog p q r u X z keep)) :
    SpaceBound W L P x k (m+n+15) := by
  have le : w ≤ (W.env L).width := by
    apply le_trans _ (width_mono W L)
    unfold width at wide
    omega
  have hx' : FitsTable (W.env L).width X := fun i j => (hx i j).trans le
  apply ret.space_bound (clip_fits _ _ _ _ hx' (fun i => (hz i).trans le) _) _ (space lay).le
  intro a ha
  rw [mem_writes] at ha
  have := lay.vHigh
  have := lay.vEnd
  have := lay.zEnd
  omega

theorem batch_space_bound (lay : BatchLayout W p q r m n l) (hx : FitsTable w X)
    (hz : FitsTable w Z) (wide : batchWidth w m n u l ≤ (W.env 0).width)
    (ret : Returned W L P x b 83 k cap (batchWrites q r m n l) (batchLog p q r u A X Z)) :
    SpaceBound W L P x k (m+l*n+18) := by
  have le : w ≤ (W.env L).width := by
    apply le_trans _ (width_mono W L)
    unfold batchWidth width at wide
    omega
  have hx' : FitsTable (W.env L).width X := fun i j => (hx i j).trans le
  apply ret.space_bound (batch_fits _ _ _ _ A hx' (fun i j => (hz i j).trans le)) _
    (batch_space ..)
  intro a ha
  rw [mem_batch] at ha
  have := lay.room
  have := lay.vEnd
  have := lay.zEnd
  omega

#print axioms clip_space
#print axioms Returned.space_at
#print axioms Returned.peak_at
#print axioms Returned.space_bound
#print axioms zero_fits
#print axioms setup_fits
#print axioms apply_fits
#print axioms clip_fits
#print axioms batch_fits
#print axioms batch_space_bound

end CVPRelease.ClipRAM
