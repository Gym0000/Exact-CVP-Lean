import ExactCVP.ReleaseRouteBatchBoundary

/-! # Concrete dirty memory at the new entry interface -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

namespace Tests
open LayerInit.Tests (caller initial)

def cell (a : Batch) (high : ℕ → ℤ) (q : ℕ) : ℤ :=
  if q = 100 then a.d else if q = 101 then a.m else if q = 102 then a.j
  else if q = 103 then a.u else if q = 104 then a.src else if q = 105 then a.mat
  else if q = 113 then a.p else if q = 116 then a.B else if 256 < q then high q else -99

noncomputable def memory (a : Batch) (high : ℕ → ℤ) : Mem :=
  Finsupp.onFinset (Finset.range 512) (fun q => if q < 512 then cell a high q else 0)
    (by intro q hq; simp only [Finset.mem_range]; by_contra hn; simp [hn] at hq)

theorem high_cell (a : Batch) (f : ℕ → ℤ) {q : ℕ} (h : 256 < q) (b : q < 512) :
    memory a f q = f q := by
  simp only [memory, Finsupp.onFinset_apply, ite_eq_left b, cell, ite_eq_left h]
  split_ifs <;> omega

theorem entry (a : Batch) (f : ℕ → ℤ) (coeff : Edge.TableAt (memory a f) a.src a.X)
    (matrix : ∀ (i : Fin (15*a.d)) (l : Fin a.m),
      memory a f (a.mat+i.val*a.m+l.val) = (a.M i l).val) : Input a (memory a f) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,coeff,matrix⟩
  all_goals simp [memory,cell]

def blank : Batch :=
  ⟨0,0,0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,257,257,258,0⟩

def root : Batch :=
  ⟨0,1,0,3,fun i _ => if i.val = 0 then -4 else if i.val = 1 then 2 else 6,
    fun i => Fin.elim0 i,257,257,260,1⟩

def rootHeap (q : ℕ) : ℤ :=
  if q = 257 then -4 else if q = 258 then 2 else if q = 259 then 6 else -77

def deep : Batch :=
  ⟨1,1,1,2,fun i _ => if i.val = 0 then -4 else 2,fun _ _ => 1,257,289,304,0⟩

def deepHeap (q : ℕ) : ℤ :=
  if q < 273 then -4 else if q < 289 then 2 else if q < 304 then 1 else -77

theorem blank_valid : Valid blank := by constructor <;> decide
theorem root_valid : Valid root := by constructor <;> decide
theorem deep_valid : Valid deep := by constructor <;> decide

theorem blank_input : Input blank (memory blank (fun _ => -77)) :=
  entry _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem root_input : Input root (memory root rootHeap) := by
  refine entry _ _ ?_ (fun i => Fin.elim0 i)
  change ∀ (i : Fin 3) (j : Fin 1), memory root rootHeap (257+i.val*1+j.val) =
    if i.val = 0 then -4 else if i.val = 1 then 2 else 6
  intro i j
  rw [high_cell _ _ (by omega) (by omega),rootHeap]
  split_ifs <;> omega

theorem deep_input : Input deep (memory deep deepHeap) := by
  apply entry
  · change ∀ (i : Fin 2) (j : Fin 16), memory deep deepHeap (257+i.val*16+j.val) =
      if i.val = 0 then -4 else 2
    intro i j
    rw [high_cell _ _ (by omega) (by omega),deepHeap]
    split_ifs <;> omega
  · change ∀ (i : Fin 15) (j : Fin 1), memory deep deepHeap (289+i.val*1+j.val) = 1
    intro i j
    rw [high_cell _ _ (by omega) (by omega),deepHeap]
    split_ifs <;> omega

theorem dirty :
    let m := memory deep deepHeap
    m 20 = -99 ∧ m 21 = -99 ∧ m 106 = -99 ∧ m 114 = -99 ∧
    m 201 = -99 ∧ m 204 = -99 ∧ m 256 = -99 ∧
    ∀ q, 304 ≤ q → q < 512 → m q = -77 := by
  intro m
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_8 =>
    intro q l u
    rw [show m q = _ from high_cell _ _ (by omega) u,deepHeap]
    split_ifs <;> omega
  all_goals simp [m,memory,cell]

/-- These tapes label supported branches. No input cell contains them. -/
def rootTape : root.Tape := fun i => decide (i.val ∈ [0,2,3,6])
def deepTape : deep.Tape := fun i => decide (i.val ∈ [0,4,6,8,11,13,15,19])

theorem deep_values :
    deep.N = 16 ∧ deep.len = 20 ∧ ticks deep = 452 ∧
    (deep.records deepTape).map RouteWord.route = [116,643] := by decide

theorem root_values :
    root.N = 4 ∧ root.len = 9 ∧ ticks root = 264 ∧
    (root.records rootTape).map RouteWord.route = [2,2,3] := by decide

theorem root_emit : cw (root.result rootTape) = [1] ∧ (root.result rootTape).length = 1 := by
  rw [← root.online_eq]
  decide

#print axioms high_cell
#print axioms entry
#print axioms blank_valid
#print axioms root_valid
#print axioms deep_valid
#print axioms blank_input
#print axioms root_input
#print axioms root_values
#print axioms deep_input
#print axioms dirty
#print axioms deep_values
#print axioms root_emit

end Tests

end CVPRelease.RouteBatch
