import ExactCVP.ReleaseRoundStartPrefix

/-! # Boundary executions in arbitrary hosts -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

namespace Boundary

open ColdCache.Boundary (current target oldCache)
open LinftySVP.Algorithm (Instr)

variable {m n p q f F : ℕ} {u v : Memory} {B : Basis m n} {t : Fin m → ℚ}

theorem shift (h : ColdCache.Input p q f B t u)
    (low : ∀ i, 220 ≤ i → i ≤ 241 → v i = u i)
    (prev : ∀ i, 265 ≤ i → i < f → v i = u i)
    (ptr : v 212 = (F:ℤ)) (le : f ≤ F) (tail : Guest.Clean F v) :
    ColdCache.Input p q F B t v := by
  refine ⟨(low _ (by decide) (by decide)).trans h.rank,
    (low _ (by decide) (by decide)).trans h.rows,(low _ (by decide) (by decide)).trans h.scale,
    (low _ (by decide) (by decide)).trans h.matrixPtr,
    (low _ (by decide) (by decide)).trans h.targetPtr,ptr,h.matrixHigh,h.targetHigh,
    h.matrixEnd.trans le,h.targetEnd.trans le,?_,?_,tail⟩
  · intro i j
    have := h.matrixHigh
    have := h.matrixEnd
    have := Edge.flat_bound i j
    exact (prev _ (by omega) (by omega)).trans (h.matrix i j)
  · intro i
    have := h.targetHigh
    have := h.targetEnd
    exact (prev _ (by omega) (by omega)).trans (h.target i)

/-- The zero-dimensional prefix uses the one real chart word. The old
link, scorer and all other scratch words are unrestricted. -/
theorem empty (dirty : Memory) (tail : Guest.Clean 265 dirty)
    (before after : Program) (time peak : ℕ) :
    let pc := before.length
    let P := before ++ program pc ++ after
    ∃ u z, let s : State := ⟨pc,u,false,time,peak⟩
      (∀ j, 165 ≤ j → j ≤ 168 → u j = dirty j) ∧ u 257 = dirty 257 ∧
      run P 93 s = PMF.pure z ∧ z.pc = pc + 247 ∧ z.halted = false ∧
      z.mem 226 = 265 ∧ z.mem 227 = 265 ∧ z.mem 265 = 1 ∧ z.mem 212 = 266 ∧
      z.mem 257 = 0 ∧ z.mem 165 = 0 ∧ z.mem 166 = 0 ∧ z.mem 167 = 265 ∧ z.mem 168 = 265 ∧
      Guest.Clean 266 z.mem ∧ DenomRAM.Billed P s z 93 := by
  intro pc P
  let a := ((dirty.update 240 0).update 241 0).update 220 1
  let u := ((a.update 221 265).update 222 265).update 212 265
  let s : State := ⟨pc,u,false,time,peak⟩
  have clean : Guest.Clean 265 u := by
    intro i hi
    have ne (j : ℕ) (hj : j < 265) : i ≠ j := by omega
    simp (disch := decide) [u,a,Finsupp.update_apply,ne,tail i hi]
  have h : ColdCache.Input 265 265 265 (0 : Basis 0 0) 0 u := by
    refine ⟨?_,?_,?_,?_,?_,?_,le_rfl,le_rfl,le_rfl,le_rfl,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,clean⟩ <;>
      simp [u,a,Finsupp.update_apply,Twice.inputDen]
  have here : At P pc (program pc) := by
    simpa only [Nat.zero_add] using (At.self P).left.right
  obtain ⟨_,_,z,path⟩ := stages (s := s) h linearIndependent_empty_type rfl here
  have out := path.output
  obtain ⟨r,k,l,d⟩ := out.bank
  have den : Twice.inputDen (0 : Basis 0 0) 0 = 1 := by simp [Twice.inputDen]
  refine ⟨u,z,?_,?_,path.deterministic,path.charged.next,path.copy.live,
    out.cols,out.cachePtr,out.canonical.trans (by rw [den]; rfl),out.cursor,out.root,
    r.trans h.rows,k.trans h.rank,l.trans h.matrixPtr,d.trans h.targetPtr,
    out.resident.clean,path.billed⟩
  · intro i lo hi
    simp only [u,a,Finsupp.update_apply]
    split_ifs <;> omega
  · simp [u,a,Finsupp.update_apply]

/-- A signed rectangle with nonadjacent score and target, an old cache at
a different scale and two live fractions immediately below the table. -/
theorem fixture (dirty : Memory) (clean : Guest.Clean 290 dirty) :
    ∃ u, ColdCache.Input 280 287 294 current target u ∧
      TurnTable.Inputs 290 1 292 1 2 u ∧ WordsAt u 290 [1,2,2,3] ∧
      CacheRAM.Materialized 265 oldCache u ∧ u 257 = dirty 257 ∧ u 286 = dirty 286 := by
  obtain ⟨a,h,old,_,_,_,link,gap,_⟩ := ColdCache.Boundary.fixture dirty clean
  let b := ((a.update 131 290).update 132 1).update 119 292
  let d := ((b.update 115 1).update 125 2).update 212 294
  obtain ⟨u,data,frame⟩ := GridFilter.install d 290 [1,2,2,3]
  have eq (i : ℕ) (hi : 220 ≤ i) (whereAt : i < 290 ∨ 294 ≤ i) : u i = a i := by
    rw [frame i whereAt]
    simp only [d,b,Finsupp.update_apply]
    split_ifs <;> omega
  have ptr : u 212 = 294 := by rw [frame _ (by decide)]; simp [d]
  have tail : Guest.Clean 294 u := fun i hi => (eq i (by omega) (.inr hi)).trans (h.clean _ (by omega))
  refine ⟨u,shift h (fun i hi lt => eq i hi (by omega))
    (fun i hi lt => eq i (by omega) (.inl lt)) ptr (by decide) tail,?_,data,
    WarmClear.Caches.keep_cache old ?_,(eq _ (by decide) (by decide)).trans link,
    (eq _ (by decide) (by decide)).trans gap⟩
  · constructor <;> rw [frame _ (by decide)] <;> simp [d,b,Finsupp.update_apply]
  · intro i lo hi
    rw [CacheRAM.cells] at hi
    exact eq i (by omega) (by omega)

#print axioms empty
#print axioms fixture
end Boundary
end CVPRelease.RoundStart
