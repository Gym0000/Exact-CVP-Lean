import ExactCVP.ReleaseCleanJoint
import ExactCVP.ReleaseCorrBatch
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseScoreRAM

/-! # A scratch interval above three independently placed resident inputs -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

/-- Runtime inputs other than the two dimensions and survivor count. -/
structure Descriptor where
  matrix : ℕ
  target : ℕ
  source : ℕ
  free : ℕ
  a : ℕ
  d : ℕ
  e : ℤ
  b : ℤ
  q : ℤ

/-- Exclusive ends. The read-only inputs may overlap, abut or be empty. -/
structure High (D : Descriptor) (u m n : ℕ) : Prop where
  xHigh : 258 ≤ D.matrix
  vHigh : 258 ≤ D.target
  sHigh : 258 ≤ D.source
  xEnd : D.matrix + m*n ≤ D.free
  vEnd : D.target + m ≤ D.free
  sEnd : D.source + u*n ≤ D.free

/-- Six winner buffers followed by the dense representatives. -/
def bases (D : Descriptor) (u n : ℕ) : Represent.Bases :=
  let keys := D.free
  let scores := keys + u
  let last := scores + u
  let winner := last + 2^n
  let best := winner + 2^n
  let out := best + 2^n
  ⟨D.matrix, D.target, D.source, ⟨keys, scores, last, winner, best, out⟩, out + u⟩

def params (D : Descriptor) (u n : ℕ) : TrimRAM.Params :=
  let scores := (bases D u n).dest + u*n
  ⟨D.a, D.d, D.e, D.b, D.q, scores, scores + u⟩

def dst (D : Descriptor) (u n : ℕ) := (params D u n).ids + u
def nextFree (D : Descriptor) (u n : ℕ) := dst D u n + u*n

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem nextFree_eq (D : Descriptor) (u n : ℕ) :
    nextFree D u n = D.free + 5*u + 3*2^n + 2*(u*n) := by
  unfold nextFree dst params bases
  dsimp only
  omega

theorem High.start (h : High D u m n) : 258 ≤ D.free :=
  h.xHigh.trans ((Nat.le_add_right ..).trans h.xEnd)

theorem High.score (h : High D u m n) (bound : nextFree D u n ≤ W.hi) :
    ScoreRAM.TableLayout W D.matrix D.target D.source (D.free+u) m n u := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  rw [nextFree_eq] at bound
  constructor <;> try simp only [Finset.disjoint_left, mem_rg]
  all_goals intros; omega

theorem High.parity (h : High D u m n) (bound : nextFree D u n ≤ W.hi) :
    ParityKeys.Layout W D.source (bases D u n).work u n := by
  have high := h.sHigh
  have last := h.sEnd
  rw [nextFree_eq] at bound
  have eq : (bases D u n).work = WinnerRAM.adjacent D.free u (2^n) := by
    simp only [bases, WinnerRAM.adjacent, WinnerRAM.Bases.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [eq]
  refine ⟨WinnerRAM.adjacent_layout (by omega) (by omega), ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  all_goals
    simp only [Finset.disjoint_left, WinnerRAM.mem_buffers, WinnerRAM.mem_tables,
      WinnerRAM.adjacent, mem_rg]
    intros
    omega

theorem scratch_bounds {i : ℕ}
    (hi : i ∈ Represent.scratch (bases D u n) u n) :
    D.free ≤ i ∧ i < (bases D u n).dest := by
  simp only [Represent.scratch, bases, Finset.mem_union, WinnerRAM.mem_buffers,
    WinnerRAM.mem_tables, mem_rg] at hi ⊢
  have := Nat.zero_le (2^n : ℕ)
  omega

theorem High.inputs (h : High D u m n) {i : ℕ}
    (hi : i ∈ Represent.sources (bases D u n) u m n) : 258 ≤ i ∧ i < D.free := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  simp only [Represent.sources, bases, Finset.mem_union, mem_rg] at hi
  omega

theorem High.original (h : High D u m n) (bound : nextFree D u n ≤ W.hi) :
    Represent.Layout W (bases D u n) u m n := by
  have start := h.start
  simp only [nextFree, dst, params] at bound
  have base : D.free ≤ (bases D u n).dest := by
    simp only [bases, Nat.add_assoc]
    exact Nat.le_add_right ..
  refine ⟨h.score (by exact bound), h.parity (by exact bound), ⟨by omega, by omega⟩,
    Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro i src buf
    have := h.inputs src
    rcases Finset.mem_union.mp buf with a | b
    · have := scratch_bounds a
      omega
    · rw [mem_rg] at b
      omega
  · intro i buf dest
    exact (Nat.not_lt_of_le (mem_rg.mp dest).1) (scratch_bounds buf).2

theorem High.layout (h : High D u m n) (bound : nextFree D u n ≤ W.hi) :
    CleanJoint.Layout W (bases D u n) (params D u n) (dst D u n) u m n := by
  have start := h.start
  have base : D.free ≤ (bases D u n).dest := by
    simp only [bases, Nat.add_assoc]
    exact Nat.le_add_right ..
  refine ⟨h.original bound, ?_, Finset.disjoint_left.mpr ?_, ?_, ?_, bound⟩
  · constructor <;> try simp only [dst, params, Finset.disjoint_left, mem_rg]
    all_goals intros; omega
  · intro i old spare
    simp only [CleanJoint.spare, dst, params, Finset.mem_union, mem_rg] at spare
    simp only [CleanJoint.earlier, Finset.mem_union, mem_rg] at old
    rcases old with (src | buf) | dest
    · have := h.inputs src
      omega
    · have := scratch_bounds buf
      omega
    · omega
  all_goals simp only [nextFree, dst, params] at bound ⊢; omega

#print axioms bases
#print axioms params
#print axioms nextFree
#print axioms High.layout

end CVPRelease.CleanSetup
