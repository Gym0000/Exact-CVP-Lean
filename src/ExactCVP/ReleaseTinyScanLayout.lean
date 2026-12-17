import ExactCVP.ReleaseTinyScanCode

/-! # Resident data, address arithmetic and a uniform width for both calls -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


/-- The two read-only regions may overlap. No memory contents enter this condition. -/
structure Separate (p : Ports) (n : ℕ) : Prop where
  matrixHigh : 256 < p.matrix
  matrixEnd : p.matrix + n*n ≤ p.free
  targetHigh : 256 < p.target
  targetEnd : p.target + n ≤ p.free

structure Layout (W : Window) (p : Ports) (n : ℕ) : Prop extends Separate p n where
  roomEnd : stop p n ≤ W.hi

structure Args (p : Ports) (n : ℕ) (s : Memory) : Prop where
  rank : s 210 = (n : ℤ)
  target : s 213 = (p.target : ℤ)
  scratch : s 216 = (p.free : ℤ)
  matrix : s 218 = (p.matrix : ℤ)

structure Input (p : Ports) (C : Table n) (b : Vec n) (s : Memory) : Prop where
  args : Args p n s
  matrix : TableAt s p.matrix C
  target : RowAt s p.target b

structure Fits (w : ℕ) (C : Table n) (b : Vec n) : Prop where
  matrix : Edge.FitsTable w C
  target : Edge.Fits w b

def payload (n w : ℕ) := w+n+3
def width (n w : ℕ) := (1 + n*(n+2)) + BackRAM.width n (payload n w) 1

/-- The candidate at the given ordinal, whether or not a basis is supplied. -/
def candidate (C : Table n) (b : Vec n) (a : ℕ) := solve C b (digits n a) n
def candidates (C : Table n) (b : Vec n) : Split.IntTable (leafCount n) n :=
  fun i => candidate C b i.val

variable {W : Window} {p : Ports} {n w a j : ℕ} {C : Table n} {b : Vec n}
  {s u y : Memory}

theorem Fits.small (f : Fits w C b) (a : ℕ) :
    Backsolve.Small (payload n w) C b (digits n a) := by
  unfold payload
  exact ⟨fun i j => (f.matrix i j).trans (by omega), fun i => (f.target i).trans (by omega),
    fun i => (Backsolve.digit_fits n a i).trans (by omega)⟩

theorem Fits.rows (f : Fits w C b) :
    Edge.FitsTable (n * Backsolve.step n (payload n w)) (candidates C b) :=
  fun i => Backsolve.solve_bound (f.small i.val) le_rfl

theorem Separate.high (l : Separate p n) : 256 < p.free :=
  l.targetHigh.trans_le ((Nat.le_add_right ..).trans l.targetEnd)

theorem cursor_mono (p : Ports) (n : ℕ) (h : j ≤ a) : cursor p n j ≤ cursor p n a :=
  Nat.add_le_add_left (Nat.mul_le_mul_right n h) _

theorem cursor_low (p : Ports) (n a : ℕ) : base p n ≤ cursor p n a :=
  Nat.le_add_right ..

theorem Layout.baseEnd (l : Layout W p n) : base p n ≤ W.hi :=
  (cursor_low ..).trans l.roomEnd

theorem Layout.freeEnd (l : Layout W p n) : p.free ≤ W.hi :=
  (Nat.le_add_right ..).trans l.baseEnd

theorem Layout.rank (l : Layout W p n) : n ≤ W.hi :=
  (Nat.le_add_left ..).trans l.baseEnd

theorem Layout.room (l : Layout W p n) : 256 < W.hi := l.high.trans_le l.freeEnd

theorem Layout.count (l : Layout W p n) : leafCount n ≤ W.hi := by
  by_cases hn : n = 0
  · subst n
    exact le_trans (show leafCount 0 ≤ 256 by decide) l.room.le
  · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans
      ((Nat.le_add_left ..).trans l.roomEnd)

theorem Layout.digit (l : Layout W p n) (ha : a < leafCount n)
    (wide : width n w ≤ (W.env 0).width) : DigitRAM.Layout W p.free n a := by
  refine ⟨l.room, l.baseEnd, DigitRAM.separate_high l.high, ?_⟩
  rw [DigitRAM.width_valid ha]
  apply le_trans _ wide
  apply le_trans _ (Nat.le_add_right ..)
  unfold MixedRadix.codeBits
  gcongr
  omega

theorem Layout.back (l : Layout W p n) (ha : a < leafCount n) :
    BackRAM.Layout W (ports p n a) n := by
  have out : cursor p n a + n ≤ W.hi := by
    rw [← cursor_step]
    exact (cursor_mono p n ha).trans l.roomEnd
  have prev : p.free + n ≤ cursor p n a := cursor_low ..
  have hi := l.high
  have me := l.matrixEnd
  have te := l.targetEnd
  have th := l.targetHigh
  unfold ports
  refine ⟨by dsimp; omega, out, l.matrixHigh, me.trans l.freeEnd, ?_, fun _ => Nat.zero_lt_one,
    ?_, fun _ => ⟨hi, l.baseEnd, ?_⟩⟩
  · apply Finset.disjoint_left.mpr
    intro x h g
    simp only [mem_rg] at h g
    omega
  · intro i
    simp only [Nat.mul_one, mem_rg]
    omega
  · apply Finset.disjoint_left.mpr
    intro x h g
    simp only [mem_rg] at h g
    omega

theorem low_sub : low ⊆ writes p n := Finset.subset_union_left

theorem ctrl_mem : ctl ∈ writes p n := low_sub (by decide)

theorem preserved (fr : SameOutside (writes p n) s u) (x : ℕ)
    (reg : 240 ≤ x ∧ x ≤ 255 ∨ 256 < x ∧ (x < p.free ∨ stop p n ≤ x))
    (hi : 256 < p.free) : u x = s x := by
  apply fr
  rw [mem_writes, mem_low]
  omega

theorem matrix_keep (l : Separate p n) (fr : SameOutside (writes p n) s u)
    (h : TableAt s p.matrix C) : TableAt u p.matrix C := by
  intro i j
  have := Edge.flat_bound i j
  have := l.matrixHigh
  have := l.matrixEnd
  exact (preserved fr _ (by omega) l.high).trans (h i j)

theorem target_keep (l : Separate p n) (fr : SameOutside (writes p n) s u)
    (h : RowAt s p.target b) : RowAt u p.target b := by
  intro i
  have := l.targetHigh
  have := l.targetEnd
  exact (preserved fr _ (by omega) l.high).trans (h i)

#print axioms Layout.digit
#print axioms Layout.back
#print axioms Fits.rows
#print axioms preserved

end CVPRelease.TinyScan
