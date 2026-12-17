import ExactCVP.ReleaseInputText
import ExactCVP.ReleaseInputLink

/-!
# Continuations in the same host program

The first part of a linked image is the hand-written 88-instruction program.
The second part is the actual compiled fragment of any fixed Text. Its
Runs witness provides a placement-independent write prefix, a final frame
and a charged execution from the exact memory left by the raw loader.
-/

namespace CVPRelease.Input

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs writePrefix_append writePrefix_mono)
open CVPBase.RAM
open Spec (Basis cvpBits)

/-- Linking takes program text only. The code is independent of all input sizes. -/
def withText (e : ℕ) (c : Text) : LinftySVP.Algorithm.Program :=
  code e ++ LinftySVP.Algorithm.Structured.fragment ctl (lowered c) (e + 88)

/-- The optional structured setup after the raw return. -/
def setup (e : ℕ) : LinftySVP.Algorithm.Program := withText e layoutText

@[simp] theorem setup_length (e : ℕ) : (setup e).length = 95 := by
  simp [setup, withText]

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}
  {xs tail : List Bool} {zs : List ℤ} {j k ticks : ℕ}
  {c : Text} {E : Finset ℕ} {w : Window} {post : LinftySVP.Algorithm.Memory → Prop}

/-- A structured suffix run, including the actual joint law and write prefix
from the original input. The span retains the instruction-bound certificate. -/
structure Followed (P : LinftySVP.Algorithm.Program) (w : Window) (c : Text)
    (E : Finset ℕ) (xs : List Bool) (s z v : LinftySVP.Algorithm.State) (j k : ℕ) : Prop where
  span : Span w (z.pc + (lowered c).size) P z v k
  pc : v.pc = z.pc + (lowered c).size
  live : v.halted = false
  localWrites : PrefixIn c z.mem k E
  localFrame : SameOutside E z.mem v.mem
  law : LinftySVP.Algorithm.run P (j + k) s = PMF.pure v
  writes : WritePrefix P s (j + k) (Finset.range (Relocate.limit xs.length) ∪ E)
  frame : SameOutside (Finset.range (Relocate.limit xs.length) ∪ E) s.mem v.mem
  well : LinftySVP.Algorithm.WellFormed v
  peak : v.peak ≤ z.peak + 2 * (v.time - z.time)

/-- Compose any certified structured continuation at the return PC. No memory
is reset, and any further instructions in the host are unrestricted. -/
theorem Returned.then_runs (h : Returned P s xs tail zs j z)
    (place : LinftySVP.Algorithm.Structured.At P (s.pc + 88)
      (LinftySVP.Algorithm.Structured.fragment ctl (lowered c) (s.pc + 88)))
    (cert : Runs w c z.mem ticks E post) :
    ∃ k v, k ≤ ticks ∧ post v.mem ∧ Followed P w c E xs s z v j k := by
  obtain ⟨u, k, steps, bound, value, fr, pre⟩ := cert
  obtain ⟨v, mem, pc, live, runs⟩ := steps z rfl
  rw [← h.pc] at place
  have span := runs P h.live place _ le_rfl
  have writes := pre P z rfl h.live place
  have supp : v ∈ (LinftySVP.Algorithm.run P k z).support := by rw [span.run]; simp
  rw [← mem] at fr value
  refine ⟨k, v, bound, value, span, pc, live h.live, pre, fr,
    (h.resume k).trans span.run, ?_, h.frame.union_trans fr, run_wellFormed h.well supp,
    LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P k z v h.well supp⟩
  exact writePrefix_append h.law (writePrefix_mono h.writes Finset.subset_union_left)
    (writePrefix_mono writes Finset.subset_union_right)

theorem Followed.resume (h : Followed P w c E xs s z v j k) (fuel : ℕ) :
    LinftySVP.Algorithm.run P (j + k + fuel) s = LinftySVP.Algorithm.run P fuel v :=
  continue_run h.law fuel

/-- Bounding the code address by 95 avoids any dependence on suffix length. -/
theorem unit_bound (L : ℕ) : (window L).unit 95 ≤ 172 * (L + 1)^2 := by
  have addr : (max (258 + 33 * L) 95).size ≤ L + 9 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have : L < 2^L := Nat.lt_two_pow_self
    omega
  change 1 + 3 * (max (258 + 33 * L) 95).size +
      (L + (max (258 + 33 * L) 95).size + 2 + 1)^2 ≤ _
  have sq := Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left addr L) 2) 1) 2
  nlinarith

variable {m n : ℕ} {B : Basis m n} {t : Fin m → ℚ}

/-- Initiate the actual fixed Text at any placement of the linked image. -/
theorem setup_placed (place : LinftySVP.Algorithm.Structured.At P s.pc (setup s.pc))
    (mem : s.mem = LinftySVP.Algorithm.loadBits (cvpBits B t)) (live : s.halted = false) :
    ∃ j z k v, Returned P s (cvpBits B t) [] (fields B t) j z ∧
      k ≤ 7 ∧ Ready B t v.mem ∧ Followed P (window (cvpBits B t).length) layoutText
        layoutWrites (cvpBits B t) s z v j k := by
  unfold setup withText at place
  have right := place.right
  rw [code_length] at right
  obtain ⟨j, z, h⟩ := placed_run (fs := (fields B t).map CVPBase.Encoding.Signed.ofInt)
    (tail := []) place.left mem live (by rw [List.append_nil]; rfl) (Or.inl rfl)
  rw [CVPBase.Encoding.integers_ofInt] at h
  obtain ⟨k, v, len, ready, path⟩ :=
    h.then_runs right (layout_runs (resident_of_result h.result))
  exact ⟨j, z, k, v, h, len, ready, path⟩

/-- The exact public run through both fragments, with costs for their common
clock and the PMF of any later suffix. The raw entry still returns at 88. -/
theorem setup_run (place : LinftySVP.Algorithm.Structured.At P 0 (setup 0))
    (B : Basis m n) (t : Fin m → ℚ) :
    let xs := cvpBits B t
    ∃ j z k v, Loaded P xs [] (fields B t) j z ∧
      Followed P (window xs.length) layoutText layoutWrites xs
        (LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)) z v j k ∧
      Ready B t v.mem ∧ v.pc = 95 ∧ v.halted = false ∧
      j + k ≤ 20 * xs.length + 44 ∧ v.time ≤ 10084 * (xs.length + 1)^2 ∧
      v.peak ≤ 20171 * (xs.length + 1)^2 ∧
      ∀ fuel, LinftySVP.Algorithm.execute P xs (j + k + fuel) =
        LinftySVP.Algorithm.run P fuel v := by
  intro xs
  obtain ⟨j, z, k, v, h, len, ready, path⟩ := setup_placed (B := B) (t := t)
    (s := LinftySVP.Algorithm.init (LinftySVP.Algorithm.loadBits xs)) place rfl rfl
  have pc : z.pc = 88 := h.pc
  have span := path.span.time
  rw [pc, layout_size] at span
  have second := span.trans (Nat.add_le_add_left (Nat.mul_le_mul (unit_bound xs.length) len) _)
  have first := (Loaded.bounds h).2.1
  have time : v.time ≤ 10084 * (xs.length + 1)^2 := by omega
  have peak := LinftySVP.Algorithm.peak_le_input_plus_twice_time P (j + k)
    (LinftySVP.Algorithm.loadBits xs) v (by rw [path.law]; simp)
  have initial := LinftySVP.Algorithm.space_loadBits_le xs
  have steps : j ≤ 20 * xs.length + 37 := h.duration
  exact ⟨j, z, k, v, h, path, ready, by rw [path.pc, pc, layout_size], path.live,
    by omega, time, by omega, path.resume⟩

end CVPRelease.Input

#print axioms CVPRelease.Input.withText
#print axioms CVPRelease.Input.setup
#print axioms CVPRelease.Input.Returned.then_runs
#print axioms CVPRelease.Input.setup_placed
#print axioms CVPRelease.Input.setup_run
