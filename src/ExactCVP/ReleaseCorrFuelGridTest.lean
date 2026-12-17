import ExactCVP.ReleaseCorrFuelBoundary

/-! # A generated table with a protected target pair in front of it -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

namespace Boundary

theorem sample_grid : (GridRAM.output sample).length = 77 ∧
    GridRAM.term 1 2 3 1 = (25,67108864) ∧
    CleanList.cap sample 0 (selected sample 1) = 19 ∧ fullTicks 1 2 3 0 = 18929 := by
  rw [GridRAM.output_length, field_bits, selected, field_bits, GridSolve.decode_eq]
  decide +kernel

/-- Select the second pair. The previous example's unrelated 36 and 100
are still present in the raw argument registers throughout this execution. -/
theorem generated (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 17 (.halt : Instr) ++ (fullCode 17 ++ rest)
    let v : State := ⟨17, fixture s, false, time, peak⟩
    ∃ k z, k ≤ 18929 ∧ run P k v = PMF.pure z ∧ z.pc = 224 ∧ z.halted = false ∧
      z.mem 126 = 19 ∧ z.mem 132 = 36 ∧ z.mem 133 = 100 ∧ z.mem 265 = 11 ∧
      z.mem 268 = 25 ∧ z.mem 269 = 67108864 ∧ z.mem 420 = s 420 ∧
      ∃ r : State, ∃ l j, k = l+j ∧ run P l v = PMF.pure r ∧
        Chunks.Follows P r (pickLog 266 1 25 67108864) ∧ run P j r = PMF.pure z := by
  intro P v
  have here : At P 17 (fullCode 17) := (At.self P).right.left
  obtain ⟨args,data,free,index,target⟩ := installed s
  have input : SelectArgs 1 2 258 0 1 v.mem := ⟨args.toHeader,args.depth,index⟩
  have hi : 1 < (GridRAM.output sample).length := by rw [sample_grid.1]; decide
  obtain ⟨z,k,h⟩ := full_placed (v := v) (a := 266) (by decide : 257 < 258)
    (by decide) free input data hi rfl here
  have cost := h.cost
  rw [field_bits,Nat.size_zero,sample_grid.2.2.2] at cost
  have cap := h.result.cap
  rw [sample_grid.2.2.1] at cap
  have pc := h.paid.pc
  rw [full_size] at pc
  obtain ⟨r,l,j,hk,_,_,first,_,paid,out,events⟩ := h.split
  have pair := (GridRAM.pack_iff (GridRAM.output sample)).mp out.grid 1 hi
  rw [GridRAM.output_at sample hi, field_bits, sample_grid.2.1] at pair
  rw [field_bits,sample_grid.2.1] at events
  obtain ⟨lo,old,tail⟩ := full_keep (by decide) h.paid.frame
  rw [field_bits] at tail
  exact ⟨k,z,cost,h.paid.law,pc,h.paid.live,cap,
    (lo 132 (by decide) (by decide) (by decide)).trans args.num,
    (lo 133 (by decide) (by decide) (by decide)).trans args.den,
    (old 265 (by decide) (by decide)).trans target,pair.1,pair.2,
    (tail 420 (by decide +kernel)).trans (by simp [v,fixture,Finsupp.update_apply]),
    r,l,j,hk,first,events,paid.law⟩

#print axioms sample_grid
#print axioms generated

end Boundary
end CVPRelease.CorrFuel
