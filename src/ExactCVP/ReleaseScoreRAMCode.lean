import ExactCVP.ReleaseScoreRAMArithmetic

/-!
# Fixed scoring texts

The two entries share the entire scoring loop. Register 28 points to the
current coefficient row and 25 holds one. Registers 26, 27 and 29 hold
the row countdown, matrix row base and target temporary. The inner loop
uses 20 through 24 and the copied stride in 202. The table adds counter
30 and output pointer 31. The only indirect write is the store via 31.
-/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open RSA.Machine.Primitives

def macOps : Ops :=
  [.mul ⟨23, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩,
   .add ⟨22, by decide⟩ ⟨23, by decide⟩ ⟨22, by decide⟩]

def dotBody : Text := .seq (block Edge.loadOps) (block macOps)

def dotText : Text := .seq (block Edge.zeroOps) (.whilePos ⟨21, by decide⟩ dotBody)

def startOps : Ops :=
  [.mul ⟨202, by decide⟩ ⟨211, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨26, by decide⟩ ⟨210, by decide⟩ ⟨25, by decide⟩,
   .const ⟨220, by decide⟩ 0]

def rowOps : Ops :=
  [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨27, by decide⟩ ⟨26, by decide⟩ ⟨202, by decide⟩,
   .add ⟨27, by decide⟩ ⟨212, by decide⟩ ⟨27, by decide⟩]

def residualOps : Ops :=
  [.add ⟨29, by decide⟩ ⟨213, by decide⟩ ⟨26, by decide⟩,
   .load ⟨29, by decide⟩ ⟨29, by decide⟩,
   .sub ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨29, by decide⟩,
   .mul ⟨22, by decide⟩ ⟨22, by decide⟩ ⟨22, by decide⟩,
   .add ⟨220, by decide⟩ ⟨22, by decide⟩ ⟨220, by decide⟩]

def rowBody : Text := .seq (block rowOps) (.seq dotText (block residualOps))

def coreText : Text := .seq (block startOps) (.whilePos ⟨26, by decide⟩ rowBody)

def singleOps : Ops := [.const ⟨25, by decide⟩ 1,
   .mul ⟨28, by decide⟩ ⟨214, by decide⟩ ⟨25, by decide⟩]

/-- Input registers 210 through 214 hold m, n, X, v and z. Return in 220. -/
def scoreText : Text := .seq (block singleOps) coreText

def tableOps : Ops := [.const ⟨25, by decide⟩ 1,
   .mul ⟨28, by decide⟩ ⟨214, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨30, by decide⟩ ⟨215, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨31, by decide⟩ ⟨216, by decide⟩ ⟨25, by decide⟩]

def advanceOps : Ops :=
  [.store ⟨31, by decide⟩ ⟨220, by decide⟩,
   .add ⟨31, by decide⟩ ⟨31, by decide⟩ ⟨25, by decide⟩,
   .add ⟨28, by decide⟩ ⟨28, by decide⟩ ⟨211, by decide⟩,
   .sub ⟨30, by decide⟩ ⟨30, by decide⟩ ⟨25, by decide⟩]

def tableBody : Text := .seq coreText (block advanceOps)

/-- Input registers as for scoreText, with 214 pointing to the coefficient
table. Register 215 holds the count and 216 the destination base. -/
def tableText : Text := .seq (block tableOps) (.whilePos ⟨30, by decide⟩ tableBody)

def scoreProgram (pc : ℕ) : Program := fragment ctl (lowered scoreText) pc
def tableProgram (pc : ℕ) : Program := fragment ctl (lowered tableText) pc

theorem score_clean : coinFree (lowered scoreText) = true := rfl
theorem table_clean : coinFree (lowered tableText) = true := rfl
theorem score_size : (lowered scoreText).size = 33 := rfl
theorem table_size : (lowered tableText).size = 44 := rfl

def dotTicks (n : ℕ) := 3 + (n*(7+3) + 3)
def rowTicks (n : ℕ) := 3 + (dotTicks n + 5)
def coreTicks (m n : ℕ) := 3 + (m*(rowTicks n + 3) + 3)
def scoreTicks (m n : ℕ) := 2 + coreTicks m n
def tableTicks (u m n : ℕ) := 4 + (u*(coreTicks m n + 4 + 3) + 3)

theorem score_rate (m n : ℕ) :
    scoreTicks m n = m*(10*n+17)+8 ∧ scoreTicks m n ≤ 17*((m+1)*(n+1)) := by
  unfold scoreTicks coreTicks rowTicks dotTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (m*n)]

theorem table_rate (u m n : ℕ) :
    tableTicks u m n = u*(m*(10*n+17)+13)+7 ∧
    tableTicks u m n ≤ 17*((u+1)*(m+1)*(n+1)) := by
  unfold tableTicks coreTicks rowTicks dotTicks
  constructor
  · ring
  · nlinarith [Nat.zero_le (u*m*n), Nat.zero_le (u*n), Nat.zero_le (m*n)]

def coreWrites : Finset ℕ := Edge.edgeWrites ∪ {26, 27, 29, 202, 220}

def scoreWrites : Finset ℕ := insert 25 (insert 28 coreWrites)

def lowWrites : Finset ℕ := insert 30 (insert 31 scoreWrites)

def tableWrites (out u : ℕ) : Finset ℕ := lowWrites ∪ rg out u

theorem mem_coreWrites {a : ℕ} :
    a ∈ coreWrites ↔ ((20 ≤ a ∧ a < 25) ∨ a = 256) ∨
      a = 26 ∨ a = 27 ∨ a = 29 ∨ a = 202 ∨ a = 220 := by
  simp only [coreWrites, Finset.mem_union, Edge.mem_edgeWrites, Finset.mem_insert,
    Finset.mem_singleton]

theorem mem_scoreWrites {a : ℕ} :
    a ∈ scoreWrites ↔ (20 ≤ a ∧ a < 30) ∨ a = 202 ∨ a = 220 ∨ a = 256 := by
  simp only [scoreWrites, Finset.mem_insert, mem_coreWrites]
  omega

theorem mem_lowWrites {a : ℕ} :
    a ∈ lowWrites ↔ (20 ≤ a ∧ a < 32) ∨ a = 202 ∨ a = 220 ∨ a = 256 := by
  simp only [lowWrites, Finset.mem_insert, mem_scoreWrites]
  omega

theorem mem_tableWrites {a out u : ℕ} :
    a ∈ tableWrites out u ↔ ((20 ≤ a ∧ a < 32) ∨ a = 202 ∨ a = 220 ∨ a = 256) ∨
      (out ≤ a ∧ a < out + u) := by
  simp only [tableWrites, Finset.mem_union, mem_lowWrites, mem_rg]

theorem core_sub : coreWrites ⊆ scoreWrites :=
  (Finset.subset_insert ..).trans (Finset.subset_insert ..)

theorem score_sub : scoreWrites ⊆ lowWrites :=
  (Finset.subset_insert ..).trans (Finset.subset_insert ..)

/-- One witness for the exact steps, footprint, and the actual indirect
access at every tick in every placement. -/
structure Traced (W : Window) (t : Text) (s e : Memory) (k : ℕ) (F : Finset ℕ) (l : Log) :
    Prop extends ExactRun W t s e k F where
  length : l.length = k
  accesses : Observed t s l

namespace Traced

variable {W : Window} {t b : Text} {s x y : Memory} {k j : ℕ} {E F : Finset ℕ} {l r : Log}

theorem seq (a : Traced W t s x k E l) (c : Traced W b x y j E r) :
    Traced W (.seq t b) s y (k+j) E (l++r) :=
  ⟨a.toExactRun.seq c.toExactRun, by rw [List.length_append, a.length, c.length],
    a.accesses.seq a.toExactRun a.length c.accesses⟩

theorem enlarge (a : Traced W t s x k E l) (h : E ⊆ F) : Traced W t s x k F l :=
  ⟨a.toExactRun.enlarge h, a.length, a.accesses⟩

theorem countdown {reg : Fin 256} {n : ℕ} {f : Fin n → Log} {I : ℕ → Memory → Prop}
    (room : ctl < W.hi) (ctrl : ctl ∈ E) (bound : n ≤ W.hi)
    (len : ∀ i, (f i).length = k)
    (count : ∀ a m, I a m → m reg.val = (a : ℤ))
    (stable : ∀ a m, I a m → I a (m.update ctl 1))
    (step : ∀ (i : Fin n) m, I (i.val+1) m →
      ∃ z, Traced W b m z k E (f i) ∧ I i.val z)
    (start : I n s) :
    ∃ z, Traced W (.whilePos reg b) s z (n*(k+3)+3) E (loopLog f n le_rfl) ∧
      I 0 z ∧ z ctl = 1 := by
  have runStep (a : ℕ) (m : Memory) (ha : a < n) (h : I (a+1) m) :
      ∃ z, ExactRun W b m z k E ∧ I a z := by
    obtain ⟨z, path, next⟩ := step ⟨a,ha⟩ m h
    exact ⟨z, path.toExactRun, next⟩
  obtain ⟨z, path, done⟩ := ExactRun.countdown room ctrl bound count stable runStep start
  refine ⟨z, ⟨path, loopLog_length len _ _, ?_⟩, done⟩
  apply Observed.countdown len count stable runStep _ start
  intro i m h
  obtain ⟨_, tr, _⟩ := step i m h
  exact tr.accesses

end Traced

#print axioms Edge.zeroOps
#print axioms Edge.loadOps
#print axioms macOps
#print axioms dotBody
#print axioms dotText
#print axioms startOps
#print axioms scoreText
#print axioms tableText
#print axioms scoreProgram
#print axioms tableProgram
#print axioms Traced.countdown

end CVPRelease.ScoreRAM
