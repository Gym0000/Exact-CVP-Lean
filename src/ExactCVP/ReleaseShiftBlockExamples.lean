import ExactCVP.ReleaseShiftBlockBoundary

/-! # A nondyadic side and a placed example in an exact-size window -/

namespace CVPRelease.ShiftBlock.Boundary

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

def constant (N : ℕ) (a : ℤ) : HighBits.Edge N := fun _ _ => a

/-- A positive minimum, a negative minimum and zero on a side that is
not a power of two. Row two has low digits 18, 6 and 2. -/
theorem three_run {m : Memory} (r : Registers 257 284 3 m)
    (input : BlockABI.SignedAt m 257 (constant 3 13) (constant 3 (-8)) (constant 3 0)) :
    Runs (window 257 284 4 3) text m (ticks 4 3) (writes 284 3) (fun u =>
      Result 257 284 4 (constant 3 13) (constant 3 (-8)) (constant 3 0) u ∧
      u 290 = 18 ∧ u 299 = 6 ∧ u 308 = 2 ∧
      u 35 = 18 ∧ u 240 = 5 ∧ u 211 = 8 ∧ u 214 = 256 ∧ u 249 = 38 ∧ u 218 = 240) := by
  have sep : apart 257 (3*(3*3)) 284 (3*(3*3)) := .inl le_rfl
  have path := resident_run (w := 4) (by decide : 0 < 3) (by decide : 256 < 257)
    (by decide : 256 < 284) (apart_disjoint sep) r.dim r.srcPtr r.basePtr input
    (fun _ _ => by change bits (13 : ℤ) ≤ 4; decide)
    (fun _ _ => by change bits (-8 : ℤ) ≤ 4; decide)
    (fun _ _ => by change bits (0 : ℤ) ≤ 4; decide)
  apply path.result
  intro u _ out
  let x := encode (constant 3 13) (constant 3 (-8)) (constant 3 0)
  have high : highest x = 18 := by unfold x; decide
  have hh : height x = 5 := by rw [height,high]; decide
  have counts : Outputs 3 (height x) u := out.outputs
  rw [hh] at counts
  exact ⟨out,(out.encoded.1 2 0).trans (by decide),(out.encoded.2.1 2 0).trans (by decide),
    (out.encoded.2.2 2 0).trans (by decide),out.peak.trans (congrArg Nat.cast high),
    counts.height,counts.side,counts.denom,counts.mult,counts.reps⟩

/-- Only the three descriptors and three input words are installed. All
other words, even 256 and 260–262, come from the arbitrary caller memory. -/
noncomputable def installOne (m : Memory) : Memory :=
  (((((m.update 210 1).update 254 257).update 212 260).update 257 (-9)).update 258 7).update 259 (-4)

def tight : Window := ⟨258,263,6,by decide⟩

theorem tight_bound : (tight.env 0).width = width 4 1 ∧ tight.hi = 260+3 := by decide

/-- The window pointer field can coincide with a signed input word.
The clock, PC, outside memory, and all scratch contents are arbitrary. -/
theorem tight_placed (P : Program) (s : State) (live : s.halted = false)
    (code : At P s.pc (program s.pc)) :
    let initial := {s with mem := installOne s.mem}
    ∃ k z, Placed tight (s.pc+244) P initial z k 257 260 4
      (constant 1 (-9)) (constant 1 7) (constant 1 (-4)) ∧
      z.mem 260 = 0 ∧ z.mem 261 = 0 ∧ z.mem 262 = 0 ∧ z.mem 240 = 1 ∧
      z.mem 204 = s.mem 204 ∧ z.mem 213 = s.mem 213 ∧ z.mem 250 = s.mem 250 := by
  intro initial
  have layout : Layout tight 257 260 1 :=
    ⟨by decide,by decide,by decide,by decide,apart_disjoint (.inl le_rfl)⟩
  have r : Registers 257 260 1 initial.mem := by
    constructor <;> simp [initial,installOne,Finsupp.update_apply]
  have input : BlockABI.SignedAt initial.mem 257
      (constant 1 (-9)) (constant 1 7) (constant 1 (-4)) := by
    refine ⟨?_,?_,?_⟩ <;> intro i j <;>
      simp [constant,initial,installOne,Finsupp.update_apply]
  obtain ⟨k,z,cert⟩ := shift_placed (w := 4) P initial (s.pc+244) (by decide : 0 < 1)
    layout r input (fun _ _ => by change bits (-9 : ℤ) ≤ 4; decide)
    (fun _ _ => by change bits (7 : ℤ) ≤ 4; decide)
    (fun _ _ => by change bits (-4 : ℤ) ≤ 4; decide)
    tight_bound.1.ge live code le_rfl
  have mem : z ∈ (run P k initial).support := by rw [cert.span.run]; simp
  have fr := cert.frame k le_rfl z mem
  have out := cert.result
  refine ⟨k,z,cert,(out.encoded.1 0 0).trans (by decide),
    (out.encoded.2.1 0 0).trans (by decide),(out.encoded.2.2 0 0).trans (by decide),
    out.outputs.height.trans (by decide),?_,?_,?_⟩
  · exact (fr 204 (by rw [mem_writes]; omega)).trans (by simp [initial,installOne,Finsupp.update_apply])
  · exact (fr 213 (by rw [mem_writes]; omega)).trans (by simp [initial,installOne,Finsupp.update_apply])
  · exact (fr 250 (by rw [mem_writes]; omega)).trans (by simp [initial,installOne,Finsupp.update_apply])

#print axioms three_run
#print axioms tight_placed

end CVPRelease.ShiftBlock.Boundary
