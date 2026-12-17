import ExactCVP.ReleaseTwice
import ExactCVP.ReleaseInput
import ExactCVP.ReleaseOutStream
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseDenomRAMTables
import ExactCVP.ReleaseDenomRAMBoundary

/-!
# Clearing denominators on the charged LinftySVP RAM

The 30-instruction `denomText` returns at the next PC. Registers 210,
211 and 212 give the pair count l, source s and destination dst. The source
holds signed numerator, positive denominator, in that order. Only 20–23,
220, 256 and the l destination cells may be written. Register 220 receives
the product, including the value one on an empty input.

* `release` gives the composable call and the exact live return in every
  embedding. `from_memory` and `list_run` are alternative entry interfaces.
* `Completed` records the two phases, bills every prefix, identifies the
  exact writes, and gives both the indirect access schedule and all written
  values. `Cut.preserved` keeps 220 unchanged throughout the second pass.
* `workBits` is max 1 (l*w) for arithmetic. `tempBits` includes the larger
  physical address width. `width_witness` exhibits the product growth.
* `twice_run`, `twice_wire_run` and `twice_placed` take the public fields
  after the two dimensions. `header_run` accepts the full resident array.
  The table contains all rows of B, then the target, with no interleaving.
* `Stage.resident_run` moves the real parser result from address 32 into
  the high source before running the same kernel. `Stage.linked_placed`
  and `cvp_release` start with the raw public CVP bit image.
* `Boundary` proves examples of the actual runs, including a negative
  numerator at the compiler control address in the low parser output.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits Memory State Program run execute space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)

variable {s dst l w r n : ℕ} {q : Fin l → Pair} {m : Memory}

/-- The canonical window needs no additional space or width premise.
All bounds apply to arbitrary previous cell contents and incoming clocks.
The postcondition includes the exact integer identities before division
is interpreted as a rational scaling. -/
theorem release (src : 257 < s) (dest : 257 < dst)
    (sep : Disjoint (rg s (2*l)) (rg dst l))
    (input : Ready s dst q m) (fit : Fits w q) :
    let hi := max (s+2*l) (dst+l)
    let W := window hi (l*w)
    let D := ∏ i, (q i).den
    Runs W denomText m (22*l+10) (footprint dst l) (fun u =>
      Ready s dst q u ∧ u 220 = (D : ℤ) ∧ 0 < D ∧ bits (u 220) ≤ workBits l w ∧
      ∀ i : Fin l, (q i).den ∣ D ∧
        u (dst+i.val) = (q i).num * ((D / (q i).den : ℕ) : ℤ) ∧
        u (dst+i.val) * (q i).den = (q i).num * (D : ℤ) ∧
        bits (u (dst+i.val)) ≤ workBits l w) ∧
    PrefixIn denomText m (22*l+10) (footprint dst l) ∧
    ∀ (P : Program) (x : State), x.mem = m → x.halted = false → At P x.pc (code x.pc) →
      ∃ y, Completed W P x y s dst w q ∧
        run P (22*l+10) x = PMF.pure y ∧ y.pc = x.pc + 30 ∧ y.halted = false ∧
        SameOutside (footprint dst l) m y.mem ∧
        y.time ≤ x.time + charge hi (x.pc+30) (l*w) l ∧
        y.peak ≤ max x.peak (space m + extraSpace s dst l w) ∧
        ∀ fuel, run P (22*l+10+fuel) x = run P fuel y := by
  intro hi W D
  have lay : Layout W s dst l := ⟨src, dest, le_max_left .., le_max_right .., sep⟩
  have eq : product q = D := product_eq q
  refine ⟨?_, by rw [← ticks_eq]; exact prefix_exact lay input, ?_⟩
  · rw [← ticks_eq, ← eq]
    apply (kernel_run lay input fit le_rfl).result
    intro u _ h
    have bound := h.bounds fit
    refine ⟨h.input, h.result, product_pos q, bound.1, fun i => ?_⟩
    exact ⟨divides q i, h.table i, by rw [h.table i, scaled_exact], bound.2 i⟩
  · rintro P x rfl live here
    obtain ⟨y, h, law, pc, running, fr, time, _, resume⟩ :=
      kernel_placed src dest sep input fit live here
    exact ⟨y, h, law, pc, running, fr, time, h.sparse_peak, resume⟩

/-- A closed public-input corollary. The entire linked image is fixed.
The physical output table and both choices of placement share the same
run, including the cost of parsing, copying and preparing descriptors. -/
theorem cvp_release (B : Basis r n) (t : Fin r → ℚ) (rest : Program) :
    let P := Stage.linked 0 ++ rest
    let xs := cvpBits B t
    let dst := Stage.dest (r*n+r)
    ∃ k z, execute P xs k = PMF.pure z ∧ z.pc = 147 ∧ z.halted = false ∧
      z.mem 220 = (Twice.inputDen B t : ℤ) ∧
      z.mem 220 = (CVPBase.Distance.denominator B t : ℤ) ∧
      Prepared B t dst z.mem ∧
      (∀ t₁ t₂, Twice.Placement t t₁ t₂ → WordsAt z.mem dst (packed (Twice.prepare B t t₁ t₂))) ∧
      k ≤ 60*xs.length + 67 ∧ z.time ≤ 15760*(xs.length+1)^3 ∧
      z.peak ≤ 31523*(xs.length+1)^3 ∧
      ∀ fuel, execute P xs (k+fuel) = run P fuel z := by
  intro P xs dst
  obtain ⟨_, _, z, _, _, out, prepared, law, pc, live, duration, time, peak, resume⟩ :=
    Stage.raw_run B t (P := P) (At.self P).left
  exact ⟨_, z, law, pc, live, prepared.common, prepared.exactDen, prepared,
    fun _ _ place => out.packed_at place, duration, time, peak, resume⟩

#print axioms pass1
#print axioms pass2
#print axioms denomText
#print axioms code
#print axioms ticks
#print axioms charge
#print axioms workBits
#print axioms tempBits
#print axioms extraSpace
#print axioms product
#print axioms scaled
#print axioms packed
#print axioms Stage.staging
#print axioms Stage.caller
#print axioms Stage.linked
#print axioms clean
#print axioms Stage.caller_clean
#print axioms pass1_exact
#print axioms pass2_exact
#print axioms kernel_run
#print axioms kernel_placed
#print axioms from_memory
#print axioms list_run
#print axioms temporary_widths
#print axioms hits_iff
#print axioms stores_exact
#print axioms Completed.sparse_peak
#print axioms public_product
#print axioms public_inputDen
#print axioms header_run
#print axioms twice_run
#print axioms twice_placed
#print axioms Stage.resident_run
#print axioms Stage.linked_placed
#print axioms Stage.raw_run
#print axioms release
#print axioms cvp_release

end CVPRelease.DenomRAM
