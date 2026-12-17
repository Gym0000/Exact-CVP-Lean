import ExactCVP.ReleaseWarmTargetsLoop

/-!
# Actual placement and log-cost resources

The width is recomputed from the field bound, independent of any larger
allowance in the caller's window. The remaining width term is logarithmic
in the largest data or code address. No halt or padding follows the loop.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

theorem row_size : (lowered row).size = 106 := rfl
theorem targets_size : (lowered targets).size = 111 := rfl

def code (pc : ℕ) : Host := TapeRAM.image targets pc

theorem code_length (pc : ℕ) : (code pc).length = 111 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans targets_size

def window (hi n b : ℕ) : Window := ⟨258, hi, width n b, by decide⟩

def time (m n b A : ℕ) := (1 + 3*A + (width n b + A + 3)^2) * ticks m n b

theorem time_eq (m n b A : ℕ) :
    time m n b A =
      (1 + 3*A + ((n+1)*(b+2)+1 + A + 3)^2) *
        (m * (78 + 16*n + 12*((1+n*(b+2)+1) + ((n+1)*(b+2)+1))) + 3) := by
  rw [time, ticks_eq, width_eq]
  rfl

variable {W : Window} {P : Host} {s z : Cpu} {m n b j hi : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

theorem Layout.resize (h : Layout W d m n) (b : ℕ) : Layout (window W.hi n b) d m n :=
  ⟨⟨h.tape.low, h.tape.high⟩, ⟨h.matrix.low, h.matrix.high⟩, ⟨h.target.low, h.target.high⟩,
   ⟨h.left.low, h.left.high⟩, ⟨h.right.low, h.right.high⟩, h.split, h.sep⟩

/-- A witness of a single returning execution, with the actual number of
instructions taken by the Euclidean loops. -/
structure Placed (hi b : ℕ) (d : Bases) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (P : Host) (s z : Cpu) (j : ℕ) : Prop where
  bound : j ≤ ticks m n b
  pc : z.pc = s.pc + 111
  live : z.halted = false
  result : Result d b B t w z.mem
  frame : SameOutside (writes d.left d.right m) s.mem z.mem
  written : WritePrefix P s j (writes d.left d.right m)
  span : Span (window hi n b) P.length P s z j

theorem targets_placed (place : Layout W d m n) (fields : Widths b B t)
    (args : Regs s.mem d n m) (src : Inputs s.mem d B t w)
    (live : s.halted = false) (here : At P s.pc (code s.pc)) :
    ∃ z j, Placed W.hi b d B t w P s z j := by
  obtain ⟨v, j, steps, bound, out, frame, pre⟩ :=
    targets_runs (place.resize b) le_rfl fields args src
  obtain ⟨z, mem, pc, running, path⟩ := steps s rfl
  subst v
  have fits : s.pc + (lowered targets).size ≤ P.length :=
    Pilot.B.drawPlacement_end here (by rw [targets_size]; decide)
  exact ⟨z, j, bound, pc, running live, out, frame, pre P s rfl live here,
    path P live here P.length fits⟩

namespace Placed

variable (h : Placed hi b d B t w P s z j)
include h

theorem run_eq : executeFor P j s = PMF.pure z := h.span.run

theorem resume {fuel : ℕ} (enough : j ≤ fuel) :
    executeFor P fuel s = executeFor P (fuel-j) z := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, LinftySVP.Algorithm.run_add, h.run_eq, PMF.pure_bind]

theorem time_bound : z.time ≤ s.time + time m n b (addrBits (max hi P.length)) :=
  h.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.bound) _)

/-- The prefix width bound also covers both calls into the normalization library. -/
theorem operands : PrefixBounds P s j hi (width n b + addrBits (max hi P.length) + 2) :=
  h.span.prefix

theorem prefix_safe :
    TapeRAM.PrefixSafe P s j (time m n b (addrBits (max hi P.length))) (writes d.left d.right m) := by
  have call : TapeRAM.Call (window hi n b) P s j 111 (writes d.left d.right m)
      (PMF.pure ()) (fun _ => z) :=
    ⟨by rw [h.run_eq, PMF.pure_map], fun _ => h.pc, fun _ => h.live,
     fun _ => h.span.time, h.span.prefix, h.written⟩
  have le : (window hi n b).unit P.length * j ≤ time m n b (addrBits (max hi P.length)) :=
    Nat.mul_le_mul_left _ h.bound
  intro k hk u hu
  obtain ⟨live, fr, clock, peak, space⟩ := call.prefix_resources k hk u hu
  exact ⟨live, fr, by omega, by omega, by omega⟩

end Placed

#print axioms code
#print axioms targets_placed
#print axioms Placed.prefix_safe
#print axioms Placed.resume
#print axioms Placed.time_bound

end CVPRelease.WarmTargets
