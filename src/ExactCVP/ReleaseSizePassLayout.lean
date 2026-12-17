import ExactCVP.ReleaseSizePassCode

/-! # Address separation, calling convention and payload widths -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

/-- The only required separation is the ordering of the cache and output. -/
structure Layout (W : Window) (a d n : ℕ) : Prop where
  high : 258 ≤ a
  gap : a + n*n ≤ d
  «end» : d + n*n + n ≤ W.hi

theorem Layout.dest (l : Layout W a d n) : 258 ≤ d :=
  l.high.trans ((Nat.le_add_right ..).trans l.gap)

theorem Layout.room (l : Layout W a d n) : 256 < W.hi := by
  have := l.dest
  have := l.end
  omega

theorem Layout.bound (l : Layout W a d n) : n ≤ W.hi :=
  (Nat.le_add_left ..).trans l.end

theorem Layout.buffers (l : Layout W a d n) : BackRAM.Buffers W a (d+n*n) n := by
  have := l.high
  have := l.gap
  have := l.end
  exact ⟨by omega, l.end, by omega, by omega, apart_disjoint (.inl (by omega))⟩

theorem Layout.slot (l : Layout W a d n) (i j : Fin n) :
    256 < d+i.val*n+j.val ∧ d+i.val*n+j.val < d+n*n ∧ d+i.val*n+j.val < W.hi := by
  have := Edge.flat_bound i j
  have := l.dest
  have := l.end
  omega

theorem slot_inj {i j r c : Fin n} (e : d+r.val*n+c.val = d+i.val*n+j.val) :
    r = i ∧ c = j := by
  have row : r.val = i.val := by
    rcases lt_trichotomy r.val i.val with h | h | h
    · have b := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at b
      omega
    · exact h
    · have b := Nat.mul_le_mul_right n h
      rw [Nat.succ_mul] at b
      omega
  rw [row] at e
  exact ⟨Fin.ext row, Fin.ext (by omega)⟩

structure Input (a d : ℕ) (C : Table n) (s : Mem) : Prop where
  dim : s 230 = (n : ℤ)
  base : s 231 = (a : ℤ)
  dest : s 232 = (d : ℤ)
  cache : TableAt s a C

/-- All columns strictly to the left of the current cursor. -/
def Built (d : ℕ) (C : Table n) (j : ℕ) (s : Mem) : Prop :=
  ∀ r c : Fin n, c.val < j → s (d+r.val*n+c.val) = Backsolve.change C r c

def low : Finset ℕ := BackRAM.scratch ∪ rg 210 6 ∪ {217} ∪ rg 233 7

def writes (d n : ℕ) := low ∪ rg d (n*n+n)

theorem mem_low {r : ℕ} : r ∈ low ↔
    (r = 202 ∨ (20 ≤ r ∧ r < 30) ∨ r = 256) ∨
    (210 ≤ r ∧ r < 216) ∨ r = 217 ∨ (233 ≤ r ∧ r < 240) := by
  simp only [low, Finset.mem_union, Finset.mem_singleton, BackRAM.mem_scratch, mem_rg,
    or_assoc]

theorem mem_writes {r : ℕ} : r ∈ writes d n ↔
    r ∈ low ∨ (d ≤ r ∧ r < d+n*n+n) := by
  rw [writes, Finset.mem_union, mem_rg, Nat.add_assoc]

theorem low_sub : low ⊆ writes d n := Finset.subset_union_left

theorem ctrl_mem : ctl ∈ writes d n := low_sub (by decide)

theorem preserved (fr : SameOutside (writes d n) s y) (hd : 258 ≤ d) :
    (∀ r, 240 ≤ r → r ≤ 255 → y r = s r) ∧
    (∀ r, 256 < r → (r < d ∨ d+n*n+n ≤ r) → y r = s r) := by
  constructor <;> intro r hr hr' <;> apply fr <;> rw [mem_writes, mem_low] <;> omega

theorem Input.keep (h : Input a d C s) (l : Layout W a d n) (fr : SameOutside (writes d n) s y) :
    Input a d C y := by
  have := l.dest
  have same (r : ℕ) (hr : 230 ≤ r) (hr' : r ≤ 232) : y r = s r := by
    apply fr
    rw [mem_writes, mem_low]
    omega
  refine ⟨(same _ (by decide) (by decide)).trans h.dim, (same _ (by decide) (by decide)).trans
    h.base, (same _ (by decide) (by decide)).trans h.dest, ?_⟩
  intro i j
  have := l.high
  have := l.gap
  have := Edge.flat_bound i j
  exact ((preserved fr l.dest).2 _ (by omega) (.inl (by omega))).trans (h.cache i j)

theorem Built.keep {j : ℕ} (h : Built d C j s) (l : Layout W a d n)
    (fr : ∀ r, 256 < r → r < d+n*n → y r = s r) : Built d C j y :=
  fun i c hc => (fr _ (l.slot i c).1 (l.slot i c).2.1).trans (h i c hc)

theorem correction_bits (fit : FitsTable w C) (i j : Fin n) :
    wordBits (correction C j i) ≤ n * Backsolve.step n w :=
  (Backsolve.solve_bound (BackRAM.column_small j fit) j.isLt.le i).trans
    (Nat.mul_le_mul_right _ j.isLt.le)

def delta (i j : Fin n) : ℤ := if i = j then 1 else 0

theorem delta_bits (i j : Fin n) : wordBits (delta i j) ≤ 1 := by
  unfold delta
  split <;> decide

/-- The extra subtraction is covered by the unused increment in the
backsolve limit, even at a cut of zero. -/
theorem change_fit (fit : FitsTable w C) : FitsTable (Backsolve.limit n w) (Backsolve.change C) := by
  intro i j
  have b := correction_bits fit i j
  have h := bits_sub_bound (delta i j) (correction C j i)
    ((delta_bits i j).trans (Nat.le_add_left 1 (n * Backsolve.step n w)))
    (b.trans (Nat.le_add_right _ 1))
  apply h.trans
  rw [Backsolve.limit, Nat.succ_mul, Backsolve.step]
  omega

theorem width_le (n w : ℕ) :
    n+1 ≤ BackRAM.width n w n ∧ Backsolve.limit n w ≤ BackRAM.width n w n := by
  unfold BackRAM.width Backsolve.limit Backsolve.step
  rw [Nat.succ_mul n]
  omega

#print axioms Layout.buffers
#print axioms preserved
#print axioms change_fit

end CVPRelease.SizePass
