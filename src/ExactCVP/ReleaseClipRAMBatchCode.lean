import ExactCVP.ReleaseClipRAMCost

/-!
# In-place table clipping, from the last row back to the first

215 holds the number of rows and 216 their base. Register 214 is local
to the loop. 223 and 224 are the remaining count and the constant one.
The variable length of each iteration accounts for its own decision.
-/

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

def batchInit : Ops :=
  [.const ⟨224, by decide⟩ 1,
   .mul ⟨223, by decide⟩ ⟨215, by decide⟩ ⟨224, by decide⟩]

def selectOps : Ops :=
  [.sub ⟨223, by decide⟩ ⟨223, by decide⟩ ⟨224, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨223, by decide⟩ ⟨211, by decide⟩,
   .add ⟨214, by decide⟩ ⟨216, by decide⟩ ⟨214, by decide⟩]

def batchBody : Text := .seq (block selectOps) applyText

def batchLoop : Text := .whilePos ⟨223, by decide⟩ batchBody

def batchText : Text := .seq setupText (.seq (block batchInit) batchLoop)

def batchProgram (pc : ℕ) : Program := fragment ctl (lowered batchText) pc

theorem batch_clean : RSA.Machine.Primitives.coinFree (lowered batchText) = true := rfl
theorem batch_size : (lowered batchText).size = 83 := rfl

def batchWrites (q r m n l : ℕ) : Finset ℕ := {214,223,224} ∪ writes q r m (l*n)

theorem mem_batch {a : ℕ} : a ∈ batchWrites q r m n l ↔
    a = 214 ∨ a = 223 ∨ a = 224 ∨ (20 ≤ a ∧ a < 30) ∨ a = 202 ∨
    (220 ≤ a ∧ a ≤ 222) ∨ a = 256 ∨ (q ≤ a ∧ a < q+m) ∨ (r ≤ a ∧ a < r+l*n) := by
  simp only [batchWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_writes,
    or_assoc]

theorem batch_space (q r m n l : ℕ) : (batchWrites q r m n l).card ≤ m+l*n+18 := by
  let low : Finset ℕ := {214,223,224,221,222} ∪ ScoreRAM.scoreWrites
  have eq : batchWrites q r m n l = low ∪ (rg q m ∪ rg r (l*n)) := by
    ext a
    simp only [mem_batch, low, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      ScoreRAM.mem_scoreWrites, mem_rg]
    omega
  rw [eq]
  apply (Finset.card_union_le ..).trans
  have h := Finset.card_union_le (rg q m) (rg r (l*n))
  have : low.card = 18 := by decide
  have hq : (rg q m).card = m := by simp [rg]
  have hr : (rg r (l*n)).card = l*n := by simp [rg]
  omega

def rowLog (p q r u : ℕ) (A : Spec.Basis m n) (X : IntTable m n) (Z : IntTable l n)
    (i : Fin l) : Log :=
  [none,none,none] ++ applyLog p q (r+i.val*n) X (Z i) (Moves.inside A u (Z i))

def batchLog (p q r u : ℕ) (A : Spec.Basis m n) (X : IntTable m n) (Z : IntTable l n) : Log :=
  setupLog q m u ++ ([none,none] ++ loopLog (rowLog p q r u A X Z) l le_rfl)

/-- Three row address operations and three loop instructions per row.
The terminal failed test and transfer cost three more instructions. -/
def loopTicks (A : Spec.Basis m n) (Z : IntTable l n) (u : ℕ) : ℕ → ℕ
  | 0 => 3
  | i+1 => 1 + (3 + applyTicks m n (if hi : i < l then Moves.inside A u (Z ⟨i,hi⟩) else false))
      + 2 + loopTicks A Z u i

def batchTicks (A : Spec.Basis m n) (Z : IntTable l n) (u : ℕ) :=
  setupTicks m u + (2 + loopTicks A Z u l)

def batchBudget (m n u l : ℕ) :=
  6*m + 5*u + 20 + l*(m*(10*n+17) + 6*n + 23)

theorem batch_rate (A : Spec.Basis m n) (Z : IntTable l n) (u : ℕ) :
    batchTicks A Z u ≤ batchBudget m n u l := by
  have rate (b : Bool) : applyTicks m n b ≤ m*(10*n+17) + 6*n + 17 := by
    unfold applyTicks branchTicks zeroTicks
    rw [(ScoreRAM.score_rate ..).1]
    split <;> omega
  have bound (k : ℕ) : loopTicks A Z u k ≤ 3 + k*(m*(10*n+17)+6*n+23) := by
    induction k with
    | zero => simp [loopTicks]
    | succ i ih =>
      rw [loopTicks, Nat.succ_mul]
      have := rate (if hi : i < l then Moves.inside A u (Z ⟨i,hi⟩) else false)
      omega
  have := bound l
  unfold batchTicks batchBudget setupTicks zeroTicks powerTicks
  omega

/-- The table may have arbitrarily many empty rows. In that case its
length is still a real counter and must fit as a word. -/
def batchWidth (w m n u l : ℕ) := max (width w m n u) l.size

structure BatchLayout (W : Window) (p q r m n l : ℕ) : Prop where
  xHigh : 258 ≤ p
  vHigh : 258 ≤ q
  zHigh : 258 ≤ r
  xEnd : p + m*n ≤ W.hi
  vEnd : q + m ≤ W.hi
  zEnd : r + l*n ≤ W.hi
  xq : Disjoint (rg p (m*n)) (rg q m)
  xr : Disjoint (rg p (m*n)) (rg r (l*n))
  qr : Disjoint (rg q m) (rg r (l*n))

theorem row_subset (r n : ℕ) (i : Fin l) : rg (r+i.val*n) n ⊆ rg r (l*n) := by
  intro a ha
  rw [mem_rg] at ha ⊢
  have := Edge.row_end i n
  omega

theorem BatchLayout.room (h : BatchLayout W p q r m n l) : 256 < W.hi := by
  have := h.vHigh
  have := h.vEnd
  omega

theorem BatchLayout.row (h : BatchLayout W p q r m n l) (i : Fin l) :
    Layout W p q (r+i.val*n) m n := by
  refine ⟨⟨h.xHigh, h.vHigh, h.zHigh.trans (Nat.le_add_right ..), h.xEnd, h.vEnd, ?_⟩,
    h.xq, h.xr.mono_right (row_subset ..), h.qr.mono_right (row_subset ..)⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) _).trans h.zEnd

theorem row_apart {i j : Fin l} (ne : i ≠ j) (r n : ℕ) :
    Disjoint (rg (r+i.val*n) n) (rg (r+j.val*n) n) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rw [mem_rg] at ha hb
  rcases lt_or_gt_of_ne ne with lt | gt
  · have h := Nat.mul_le_mul_right n (show i.val+1 ≤ j.val from lt)
    rw [Nat.succ_mul] at h
    omega
  · have h := Nat.mul_le_mul_right n (show j.val+1 ≤ i.val from gt)
    rw [Nat.succ_mul] at h
    omega

#print axioms batchText
#print axioms batchProgram
#print axioms batch_rate
#print axioms batch_space
#print axioms batch_size
#print axioms batch_clean
#print axioms row_subset
#print axioms row_apart
#print axioms BatchLayout.room
#print axioms BatchLayout.row
#print axioms mem_batch

end CVPRelease.ClipRAM
