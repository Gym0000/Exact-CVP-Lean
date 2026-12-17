import ExactCVP.ReleaseCutGramRead

/-!
# Calling the prefix program on a cleared rational instance

A cleared source consists of n contiguous columns in the original
order and then the cleared target. The written destination can still
contain arbitrary data at entry. No prefix determinants are supplied.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main
open RSA.RAM.Lib (PrefixIn rg)
open RSA.RAM.Lib.Compose (Runs)
open GramCore (Column Data)
open GramRAM
open GramScale (columns rhs tab)
open Spec (Basis cvpBits)

variable {W : Window} {p q m n k : ℕ} {x : Memory} {s : State} {P : Program}
  {A : Data m n} {t : Column m} {B : Basis m n} {v : Fin m → ℚ}

/-- A caller choosing a new cut only has to set one word of the input. -/
theorem with_count (hq : 257 < q) (h : FullInput p q A t x) (k : ℕ) :
    CutInput p q A t k (x.update 217 (k : ℤ)) := by
  have same : SameOutside {217} x (x.update 217 (k : ℤ)) :=
    (SameOutside.refl _ x).update (Finset.mem_singleton_self _) _
  refine ⟨⟨(same _ (by simp)).trans h.dim, (same _ (by simp)).trans h.pivot,
    (same _ (by simp)).trans h.original, (same _ (by simp)).trans h.count, ?_⟩, by simp⟩
  exact fun j hj a => (same _ (by rw [Finset.mem_singleton]; omega)).trans (h.xs j hj a)

/-- The readback is a postcondition of a genuine composable RAM call. -/
theorem query_runs (lay : GramLayout W p q m n)
    (input : CutInput p q (columns B v) (rhs B v) k x)
    (hk : k ≤ n) (hB : LinearIndependent ℚ B.col)
    (wide : 3*GramActual.field m n (cvpBits B v).length ≤ W.width) :
    Runs W cutText x (ticks m n k) (writes p m n) (fun u =>
      Computed p q (cvpBits B v).length (columns B v) (rhs B v) k u ∧ Readback p q B v k u) := by
  apply (cut_runs lay input hk (GramScale.independent B v hB) (cleared_small B v) wide).result
  exact fun _ _ done => ⟨done, recover hB hk done.final⟩

/-- A single cleared input supports independent calls at every cut,
even when the caller leaves all old output and scratch values in place. -/
theorem all_cuts (hp : 257 < p) (hq : 257 < q)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (input : FullInput p q (columns B v) (rhs B v) x) (hB : LinearIndependent ℚ B.col) :
    let W := window p q m n (cvpBits B v).length
    ∀ k ≤ n, Runs W cutText (x.update 217 (k : ℤ)) (ticks m n k) (writes p m n)
      (Readback p q B v k) := by
  intro W k hk
  exact (query_runs (layout _ hp hq sep) (with_count hq input k) hk hB le_rfl).result
    fun _ _ out => out.2

/-- A live arbitrary embedding, with rational readback at return and at
each of the intermediate loop heads on that very execution. -/
theorem client (hp : 257 < p) (hq : 257 < q)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (input : CutInput p q (columns B v) (rhs B v) k s.mem)
    (hk : k ≤ n) (hB : LinearIndependent ℚ B.col)
    (live : s.halted = false) (here : At P s.pc (cutProgram s.pc)) :
    let w := (cvpBits B v).length
    let W := window p q m n w
    Runs W cutText s.mem (ticks m n k) (writes p m n) (Readback p q B v k) ∧
    PrefixIn cutText s.mem (ticks m n k) (writes p m n) ∧
    ∃ z, Execution W P s z p q w (columns B v) (rhs B v) k ∧
      Readback p q B v k z.mem ∧ readTable z.mem p m n = tab B v k ∧
      readProjection z.mem (Twice.inputDen B v) m (n-k) = Projector.image B k ∧
      readTarget z.mem (Twice.inputDen B v) m = RationalChart.projectOff B k v ∧
      ∀ i ≤ k, ∃ y, run P (headTicks m n i) s = PMF.pure y ∧
        y.pc = s.pc+13 ∧ y.halted = false ∧ y.mem 217 = ((k-i : ℕ) : ℤ) ∧
        Readback p q B v i y.mem ∧ run P (loopTicks m (n-k) (k-i)) y = PMF.pure z := by
  intro w W
  obtain ⟨cert, pre, z, h⟩ := program (layout w hp hq sep) input hk
    (GramScale.independent B v hB) (cleared_small B v) le_rfl live here
  have out := recover hB hk h.placed.result.final
  refine ⟨cert.result (fun _ _ done => recover hB hk done.final), pre, z, h, out, out.table,
    out.projection, out.target, ?_⟩
  intro i hi
  obtain ⟨y, path, pc, running, head, tail⟩ := h.cuts i hi
  exact ⟨y, path, pc, running, head.left, recover hB (hi.trans hk) head.table, tail⟩

#print axioms with_count
#print axioms query_runs
#print axioms all_cuts
#print axioms client
end CVPRelease.CutGram
