import ExactCVP.ReleaseLayerJoinPhysical

/-!
# Small, dirty test memories

The fixture reuses the table test's address convention and negative
sentinel. It supplies IDs in reverse order, including for all ties.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem

namespace CVPRelease.LayerJoin.Tests
open RouteKeysRAM (Table)
open RouteKeysRAM.Tests (Small image window sentinel)

def buffers : Buffers := ⟨560,580,600,620,350,660⟩
def ids (a : Table) := (List.finRange a.u).reverse

noncomputable def cell (a : Table) (B q : ℕ) : ℤ :=
  if q = 110 then 350
  else if q = 111 then 660
  else if q = 112 then 4
  else if q = 204 then (B : ℤ)
  else if h : 560 ≤ q ∧ q-560 < (ids a).length then (((ids a).get ⟨q-560,h.2⟩).val : ℤ)
  else image a q

noncomputable def start (a : Table) (B : ℕ) : Mem :=
  Finsupp.onFinset (Finset.range 675) (fun q => if q < 675 then cell a B q else 0)
    (by intro q h; rw [Finset.mem_range]; by_contra hn; simp [hn] at h)

variable {a : Table} {B q : ℕ}

theorem atCell (hq : q < 675) : start a B q = cell a B q := by
  simp only [start,Finsupp.onFinset_apply,ite_eq_left hq]

theorem same (lo : q < 110 ∨ 256 < q) (hi : q < 560) : start a B q = image a q := by
  rw [atCell (by omega)]
  unfold cell
  simp only [ite_eq_right (by omega : q ≠ 110),ite_eq_right (by omega : q ≠ 111),
    ite_eq_right (by omega : q ≠ 112),ite_eq_right (by omega : q ≠ 204),
    dite_eq_right (by omega : ¬(560 ≤ q ∧ q-560 < (ids a).length))]

structure Fits (a : Table) : Prop extends Small a where
  srcSize : a.u*a.n ≤ 50
  count : a.u ≤ 6

theorem entry (h : Fits a) (B : ℕ) : Entry a buffers 2 (ids a) (start a B) := by
  have old := h.input
  have table : RouteKeysRAM.Input a (start a B) := by
    refine ⟨?_,?_,?_,?_⟩
    · constructor <;> rw [same (by decide) (by decide)]
      exact old.dim
      exact old.cols
      exact old.level
      exact old.rows
      exact old.src
      exact old.mat
      exact old.paths
      exact old.tmp
      exact old.keys
      exact old.flags
    · intro i j
      have src := h.src
      have dim := h.srcSize
      have lt := Edge.flat_bound i j
      unfold Table.n at dim
      rw [same (by omega) (by omega)]
      exact old.coeff i j
    · intro i j
      have mat := h.mat
      have dim := h.entries
      have lt := Edge.flat_bound i j
      rw [same (by omega) (by omega)]
      exact old.entry i j
    · intro i
      have path := h.paths
      have len := h.count
      rw [same (by omega) (by omega)]
      exact old.pathsAt i
  refine ⟨table,?_,?_,?_,List.reverse_perm _,?_⟩
  · constructor <;> rw [atCell (by decide)] <;> rfl
  · rw [atCell (by decide)]
    rfl
  · rw [atCell (by decide)]
    rfl
  · apply Radix.ids_iff.mp
    intro i hi
    have len : (ids a).length = a.u := by simp [ids]
    have bound := h.count
    change start a B (560+i) = _
    rw [atCell (by omega)]
    simp [cell,hi]
    split_ifs <;> omega

theorem quota (a : Table) (B : ℕ) : start a B 204 = (B : ℤ) := by
  rw [atCell (by decide)]
  rfl

theorem space (h : Fits a) (cap : B ≤ 6) (size : B*a.n ≤ 50) (t : ℕ) (lanes : t ≤ 40) :
    Space (window a) a buffers 2 B t := by
  have src := h.src
  have mat := h.mat
  have path := h.paths
  have tmp := h.tmp
  have dim := h.srcSize
  have count := h.count
  have entries := h.entries
  have minWidth : 16 ≤ (window a).width := by
    change 16 ≤ a.width
    unfold Table.width
    omega
  refine ⟨h.layout,?_,(Setup.size_self _).trans (by omega),
    (Setup.size_self _).trans (by omega),by decide,?_,?_⟩
  · have := h.dim
    simp only [apart,buffers]
    omega
  · constructor
    all_goals try apply Finset.disjoint_left.mpr
    all_goals simp only [window,buffers,Buffers.emit,EmitPairs.sources,EmitPairs.outputs,
      Finset.mem_union,mem_rg]
    all_goals omega
  · apply Finset.disjoint_left.mpr
    simp only [work,buffers,Buffers.emit,EmitPairs.outputs,RouteKeysRAM.sources,Finset.mem_union,mem_rg]
    omega

theorem middleSpace (h : Fits a) : MiddleSpace (window a) a buffers 2 := by
  have key := h.keys
  have flag := h.flags
  have count := h.count
  refine ⟨space h count h.srcSize (2*a.u) (by omega),?_⟩
  constructor
  · constructor <;> simp only [window,Buffers.scan,buffers,apart] <;> omega
  all_goals first | omega | (simp only [window,Buffers.scan,buffers,apart]; omega)

theorem rootSpace (h : Fits a) (cap : B ≤ 6) (size : B*a.n ≤ 50) :
    RootSpace (window a) a buffers 2 B := by
  have key := h.keys
  have flag := h.flags
  have count := h.count
  refine ⟨space h cap size (4*a.u) (by omega),?_⟩
  constructor
  · constructor <;> simp only [window,Buffers.scan,buffers,apart] <;> omega
  all_goals first | omega | (simp only [window,Buffers.scan,buffers,apart]; omega)

end CVPRelease.LayerJoin.Tests
