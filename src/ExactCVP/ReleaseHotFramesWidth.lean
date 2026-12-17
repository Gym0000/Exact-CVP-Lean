import ExactCVP.ReleaseHotFramesHandoff

/-! # Width of the original saved bank -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

/-- Compute the proof budget solely from the live words. This is never
an instruction of the host or a parameter of its program. -/
noncomputable def savedWidth (s : Memory) :=
  max (bits (s 257)) ((left.bank.toFinset.erase 158).sup fun i => bits (s i))

theorem saved_fits (s : Memory) : Words (savedWidth s) s := by
  refine ⟨le_max_left .., fun i hi ne => le_max_of_le_right ?_⟩
  exact Finset.le_sup (f := fun j => bits (s j))
    (Finset.mem_erase.mpr ⟨ne, List.mem_toFinset.mpr hi⟩)

end CVPRelease.HotFrames
