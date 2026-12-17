import ExactCVP.ReleaseDenomRAMResident

/-! # From the public CVP bit image to the shared integer input -/

namespace CVPRelease.DenomRAM.Stage

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open Edge (ExactRun)
open Spec (Basis cvpBits)

variable {W : Window} {m u : Memory} {l r n k : ℕ} {f : Fin (2*l) → ℤ}

open LinftySVP.Algorithm (execute init loadBits peak_le_initial_plus_twice_elapsed)

variable {B : Basis r n} {t : Fin r → ℚ} {P : Program} {x : State}

/-- The unchanged loader, then the optional adapter and the two-pass text. -/
def linked (pc : ℕ) : Program := Input.withText pc caller

theorem linked_length (pc : ℕ) : (linked pc).length = 147 := by
  rw [linked, Input.withText, List.length_append, Input.code_length,
    LinftySVP.Algorithm.Structured.fragment_length, caller_size]

/-- Exact continuation time after the parser, with the parser's original
duration and clocks. The complete frame and write prefix are in Followed. -/
theorem linked_placed (here : At P x.pc (linked x.pc))
    (mem : x.mem = loadBits (cvpBits B t)) (live : x.halted = false) :
    let l := r*n+r
    let xs := cvpBits B t
    ∃ j y z, Input.Returned P x xs [] (Input.fields B t) j y ∧
      Input.Followed P (window (limit l) xs.length) caller (allWrites l)
        xs x y z j (callerTicks l) ∧
      Written (source l) (dest l) (pairs B t) z.mem ∧ Prepared B t (dest l) z.mem ∧
      z.pc = x.pc + 147 := by
  intro l xs
  unfold linked Input.withText at here
  obtain ⟨j, y, parsed, res⟩ := Input.cvp_placed B t here.left mem live
  have right := here.right
  rw [Input.code_length, ← parsed.pc] at right
  obtain ⟨a, path, out⟩ := caller_exact (W := window (limit l) xs.length) res le_rfl le_rfl
  obtain ⟨z, hm, pc, running, hosts⟩ := path.steps y rfl
  have span := hosts P parsed.live right _ le_rfl
  have supp : z ∈ (run P (callerTicks l) y).support := by rw [span.run]; simp
  have pre := path.writes P y rfl parsed.live right
  have fr : SameOutside (allWrites l) y.mem z.mem := hm.symm ▸ path.frame
  refine ⟨j, y, z, parsed, ⟨span, pc, running parsed.live, path.writes, fr,
    (parsed.resume _).trans span.run, ?_, parsed.frame.union_trans fr,
    Verdict.run_wellFormed P _ parsed.well supp,
    peak_le_initial_plus_twice_elapsed P _ y z parsed.well supp⟩,
    hm.symm ▸ out.1, hm.symm ▸ out.2, ?_⟩
  · exact writePrefix_append parsed.law (writePrefix_mono parsed.writes Finset.subset_union_left)
      (writePrefix_mono pre Finset.subset_union_right)
  · rw [pc, parsed.pc, caller_size, Nat.add_assoc]

theorem unit_le {N : ℕ} (fit : l ≤ N) :
    (window (limit l) N).unit 147 ≤ 172*(N+1)^2 := by
  have a : addressBits (max (limit l) 147) ≤ addressBits (max (258+33*N) 95) :=
    Nat.size_le_size (by unfold limit dest source; omega)
  apply le_trans _ (Input.unit_bound N)
  change 1 + 3*addressBits (max (limit l) 147) +
    (N + addressBits (max (limit l) 147) + 2 + 1)^2 ≤
    1 + 3*addressBits (max (258+33*N) 95) + (N + addressBits (max (258+33*N) 95) + 2 + 1)^2
  gcongr

/-- End-to-end charged execution, with no dimension, rank, product, memory
or width hypotheses. Fuel after the live exit belongs to the caller. -/
theorem raw_run (B : Basis r n) (t : Fin r → ℚ) (here : At P 0 (linked 0)) :
    let l := r*n+r
    let xs := cvpBits B t
    ∃ j y z, Input.Loaded P xs [] (Input.fields B t) j y ∧
      Input.Followed P (window (limit l) xs.length) caller (allWrites l)
        xs (init (loadBits xs)) y z j (callerTicks l) ∧
      Written (source l) (dest l) (pairs B t) z.mem ∧ Prepared B t (dest l) z.mem ∧
      execute P xs (j + callerTicks l) = PMF.pure z ∧ z.pc = 147 ∧ z.halted = false ∧
      j + callerTicks l ≤ 60*xs.length + 67 ∧
      z.time ≤ 15760*(xs.length+1)^3 ∧ z.peak ≤ 31523*(xs.length+1)^3 ∧
      ∀ fuel, execute P xs (j + callerTicks l + fuel) = run P fuel z := by
  intro l xs
  obtain ⟨j, y, z, parsed, joined, out, prepared, pc⟩ :=
    linked_placed (B := B) (t := t) (x := init (loadBits xs)) here rfl rfl
  have fit : l ≤ xs.length := Wire.cvpBits_entry_count B t
  have length : j ≤ 20*xs.length+37 := parsed.duration
  have count := caller_linear l
  have pos : y.pc = 88 := parsed.pc
  have cost := joined.span.time
  rw [pos, caller_size] at cost
  have upper : callerTicks l ≤ 40*(xs.length+1) := by omega
  have after := cost.trans (Nat.add_le_add_left (Nat.mul_le_mul (unit_le fit) upper) _)
  have before : y.time ≤ 8880*(xs.length+1)^2 := (Input.Loaded.bounds parsed).2.1
  have time : z.time ≤ 15760*(xs.length+1)^3 := by
    apply after.trans
    apply (Nat.add_le_add_right before _).trans
    nlinarith
  have peak := LinftySVP.Algorithm.peak_le_input_plus_twice_time P (j + callerTicks l)
    (loadBits xs) z (by rw [joined.law]; simp)
  have space := LinftySVP.Algorithm.space_loadBits_le xs
  refine ⟨j, y, z, parsed, joined, out, prepared, joined.law, pc, joined.live,
    by omega, time, ?_, joined.resume⟩
  nlinarith

theorem raw_append (rest : Program) (B : Basis r n) (t : Fin r → ℚ) :
    let P := linked 0 ++ rest
    let xs := cvpBits B t
    ∃ k z, execute P xs k = PMF.pure z ∧ z.pc = 147 ∧ z.halted = false ∧
      Prepared B t (dest (r*n+r)) z.mem ∧ k ≤ 60*xs.length + 67 ∧
      z.time ≤ 15760*(xs.length+1)^3 ∧ z.peak ≤ 31523*(xs.length+1)^3 ∧
      ∀ fuel, execute P xs (k+fuel) = run P fuel z := by
  intro P xs
  obtain ⟨_, _, z, _, _, _, out, law, pc, live, steps, time, peak, resume⟩ :=
    raw_run B t (P := P) (At.self P).left
  exact ⟨_, z, law, pc, live, out, steps, time, peak, resume⟩

#print axioms linked
#print axioms linked_placed
#print axioms raw_run
#print axioms raw_append

end CVPRelease.DenomRAM.Stage
