import ExactCVP.ReleaseTabAllocateEntry
import ExactCVP.ReleaseTabAllocateBoundary

/-! Minimal frontier tests. All three empty intervals meet at word 265,
and scratch, the allocation and the rest of the old memory are arbitrary. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

namespace Minimum

def D : Bases := ⟨265, 265, 265, 265⟩
def c : Scalars := ⟨4, 2, 3, 7⟩

noncomputable def install (s : Memory) (u l : ℕ) : Memory :=
  let a := ((s.update 113 265).update 117 u).update 118 265
  let b := (((a.update 140 0).update 141 l).update 142 265).update 143 265
  (((b.update 144 4).update 145 2).update 146 3).update 147 7

theorem high (s : Memory) (u l i : ℕ) (hi : 256 < i) : install s u l i = s i := by
  have ne (q : ℕ) (low : q ≤ 147) : i ≠ q := by omega
  simp [install, Finsupp.update_apply, ne]

theorem ports (s : Memory) (u l : ℕ) : Ports D c 0 l u (install s u l) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [c, D, install, Finsupp.update_apply]

theorem valid (s : Memory) (u l : ℕ) (empty : u*l = 0) : Valid (install s u l) := by
  have p := ports s u l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bases, p.raw, p.count, p.free, p.durable.ambient, p.durable.stride,
      p.durable.matrix, p.durable.target, Int.toNat_natCast, D]
    constructor <;> simp [empty]
  all_goals norm_num [p.count, p.durable.ambient, p.durable.stride, p.durable.rank,
    p.durable.scale, p.durable.denominator, c]

def X (l : ℕ) : IntTable 0 l := fun i => Fin.elim0 i
def y : Fin 0 → ℤ := fun i => Fin.elim0 i
def A (l : ℕ) : Basis 0 l := fun i => Fin.elim0 i
def t : Fin 0 → ℚ := fun i => Fin.elim0 i

theorem rep (l : ℕ) : Represents c (X l) y (A l) t (3/7) :=
  ⟨by decide, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by decide, by norm_num [c]⟩

/-- The stride can exceed the entire address range when u is zero. -/
theorem no_rows (s : Memory) (l pc : ℕ) :
    let P := LayerInit.Tests.caller caller pc
    let a := LayerInit.Tests.initial (install s 0 l) pc
    ∃ z j, run P j a = PMF.pure z ∧ z.pc = pc+461 ∧ z.mem 41 = 0 ∧
      z.mem 218 = 265 ∧ z.mem 113 = 265 ∧ TrimRAM.readRows l z.mem = [] ∧
      ∀ i ≤ j, ∀ v ∈ (run P i a).support, ∀ q > 256, v.mem q = s q := by
  intro P a
  have layout : Below D 0 l 0 := by constructor <;> simp [D]
  have input : Input D c (X l) y [] a.mem :=
    ⟨ports s 0 l, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨z, j, e, free, out, count, _, _, _, _, read, all⟩ :=
    empty_placed (a := a) layout input (rep l) rfl (LayerInit.Tests.placed caller pc)
  exact ⟨z, j, e.path.path, e.returned.1, count, out.trans input.ports.free,
    free.trans input.ports.free, read, fun i le v mem q hi => (all i le v mem q hi).trans
      (high s 0 l q hi)⟩

/-- The same endpoint with three empty tuples reserves exactly nine
words. Its first output rank traces to the third occurrence. -/
theorem three_empty (s : Memory) (pc : ℕ) :
    let P := LayerInit.Tests.caller caller pc
    let a := LayerInit.Tests.initial (install s 3 0) pc
    ∃ z j, run P j a = PMF.pure z ∧ z.pc = pc+461 ∧ z.mem 41 = 1 ∧
      z.mem 218 = 274 ∧ z.mem 113 = 274 ∧ origin 265 3 z.mem 0 = 2 ∧
      TrimRAM.readRows 0 z.mem = [fun _ => 0] ∧
      ∀ i ≤ j, ∀ v ∈ (run P i a).support, ∀ q ≥ 274, v.mem q = s q := by
  intro P a
  let x : Coeff 0 := fun _ => 0
  have layout : Below D 0 0 3 := by constructor <;> decide
  have input : Input D c (X 0) y [x,x,x] a.mem :=
    ⟨ports s 3 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ d => Fin.elim0 d⟩
  obtain ⟨z, j, e, free, out, _, count, read, id, tail⟩ :=
    zero_rank_placed (a := a) x [x,x] layout input (rep 0)
      (by rw [TableRows.margin_eq]; positivity) rfl (LayerInit.Tests.placed caller pc)
  exact ⟨z, j, e.path.path, e.returned.1, count, out.trans free, free, id, read,
    fun i le v mem q hi => (tail i le v mem q hi).trans (high s 3 0 q (by omega))⟩

#print axioms valid
#print axioms no_rows
#print axioms three_empty

end Minimum
end CVPRelease.TabAllocate
