import ExactCVP.ReleaseRootReturnCalls

/-! # At stride zero the row count remains observable -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)

namespace Test

variable {m H : ℕ} {D : Data m 0} {P : Program} {s : State}

/-- Any multiplicity of the empty row can occupy the empty interval.
The actual row count still passes through 117 to 128. -/
theorem zero_stride (h : Stored D H s.mem) (live : s.halted = false)
    (clean : Guest.Clean (H+14) s.mem) (site : Guest.Placed P s.pc (hot s.pc)) (k : ℕ) :
    let v := ((s.mem.update 117 k).update 118 (H+14:ℕ)).update 113 (H+14:ℕ)
    let y := { s with mem := v }
    let xs : List (Coeff 0) := List.replicate k 0
    ∃ u z, Hot D H (H+14) (H+14) xs P y u z ∧
      AppendRoots.readback 0 y.mem = xs ∧ u.mem 128 = (k:ℤ) ∧ u.mem 127 = u.mem 129 ∧
      TrimRAM.readRows 0 z.mem = D.out xs ∧ z.mem 257 = s.mem 257 := by
  intro v y xs
  have same (i : ℕ) (hi : 140 ≤ i) : y.mem i = s.mem i := by
    simp [y,v,Finsupp.update_apply,show i ≠ 113 by omega,show i ≠ 117 by omega,show i ≠ 118 by omega]
  have top := h.inputs.high
  have back : Back D H (H+14) (H+14) xs y := by
    refine ⟨h.keep (B:=H+14) (fun i lo _ => same i (by omega)) le_rfl (same _ (by decide)),
      le_rfl,?_,?_,?_,fun _ j => Fin.elim0 j,by simp,?_,live⟩
    · simp [y,v,Finsupp.update_apply,xs]
    · simp [y,v,Finsupp.update_apply]
    · simp [y,v]
    · intro i hi
      exact (same i (by omega)).trans (clean i hi)
  obtain ⟨u,z,r⟩ := hot_execute back site
  obtain ⟨a,b,c⟩ := r.adapter.copied
  exact ⟨u,z,r,back.read,by rw [b,back.count]; simp [xs],
    by rw [a,c,back.free,back.ptr],r.result.decoded,
    (r.high.gap (by omega)).trans (same 257 (by decide))⟩

#print axioms zero_stride

end Test
end CVPRelease.RootReturn
