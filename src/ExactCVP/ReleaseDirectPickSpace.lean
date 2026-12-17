import ExactCVP.ReleaseDirectPickCold

/-! # Sparse space on actual supported prefixes -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open LinftySVP.Algorithm (run_support_extend)
local notation "ramSpace" => LinftySVP.Algorithm.space
open FlagImage (Local)

variable {m n u w : ℕ} {d : Site} {A : Basis m n} {t : Fin m → ℚ}
  {xs : List (Coeff n)} {P : Program} {s a z : State}

variable {k i B : ℕ} {v : State}

noncomputable def baseline (a : State) := max a.peak (ramSpace a.mem)

/-- The host may start with a recorded peak below the size of its own memory. -/
theorem prefix_cost (path : run P k s = PMF.pure z) (price : z.time ≤ s.time+B)
    (hi : i ≤ k) (hv : v ∈ (run P i s).support) :
    v.time ≤ s.time+B ∧ baseline v ≤ baseline s + 2*B := by
  obtain ⟨y,endAt,tail⟩ := run_support_extend P s v hi hv
  rw [path,PMF.mem_support_pure_iff] at endAt
  subst y
  have cost := (FasterSVP.RAM.run_mono _ _ _ _ tail).1.trans price
  have growth : baseline v + 2*s.time ≤ baseline s + 2*v.time := TapeRAM.run_growth hv
  exact ⟨cost,by omega⟩

/-- Count only addresses whose contents actually differ, without counting
the gap before the caller's buffers or untouched high memory. -/
noncomputable def changed (a b : Memory) :=
  (a.support ∪ b.support).filter (fun i => a i ≠ b i)

theorem Placed.sparse (r : Placed d A t xs w P s z)
    (hi : i ≤ ticks xs.length m n) (hv : v ∈ (run P i s).support) :
    let cost := price d xs.length m n w s.pc
    v.time ≤ s.time+cost ∧ v.peak ≤ baseline s + 2*cost ∧
      ramSpace v.mem ≤ baseline s + 2*cost ∧
      (changed s.mem v.mem).card ≤ 49 + (xs.length*n+xs.length+n) ∧
      Protected d xs.length n s.mem v.mem := by
  intro cost
  have kept := r.every i hi v hv
  have sub : changed s.mem v.mem ⊆ writes d xs.length n := by
    intro j hj
    by_contra outside
    exact (Finset.mem_filter.mp hj).2 (kept.frame j outside).symm
  obtain ⟨time,peak⟩ := prefix_cost r.paid.run_eq r.time hi hv
  exact ⟨time,(max_le_iff.mp peak).1,(max_le_iff.mp peak).2,
    (Finset.card_le_card sub).trans_eq (space r.input.bounds),kept⟩

theorem local_space (r : Local P s z B) :
    baseline z ≤ baseline s + 2*B := by
  obtain ⟨j,_,path⟩ := r.run
  exact (prefix_cost (v:=z) path r.time le_rfl (by rw [path]; simp)).2

#print axioms prefix_cost
#print axioms Placed.sparse
#print axioms local_space

end CVPRelease.DirectPick
