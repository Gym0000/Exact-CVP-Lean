import ExactCVP.ReleaseColumnRAMClient

/-!
# Composition at the two live entry points

The same text can be followed by arbitrary program bytes, by a Text
fragment, or by a continuation inside Ports.image. The last lemma
accounts for the deterministic prefix in a subsequent refinement.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (execute loadBits init)
open SafeStart (free)

variable {m n d : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P rest : Program} {x z : State} {c : Schedule}

theorem ticks_le_fee (B : Basis m n) (t : Fin m → ℚ) :
    ticks m n ≤ fee (cvpBits B t).length := by
  apply (ticks_le (Wire.cvpBits_entry_count B t)).trans
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem Placed.prepend {α : Type} {μ : PMF (Flow.Exit α)}
    (h : Placed c B t P x z) (tail : Flow.Segment P z d μ) :
    Flow.Segment P x (fee (cvpBits B t).length+d) (μ.map (Flow.Exit.after (ticks m n))) :=
  (tail.prepend h.law).weaken (Nat.add_le_add_right (ticks_le_fee B t) _)

/-- Place the fragment between arbitrary host pieces at the current PC. -/
theorem phase_append (before after : Program) (entry : Entry c B t x.mem)
    (pc : x.pc = before.length) (live : x.halted = false) :
    let P := before ++ code before.length ++ after
    ∃ z, Placed c B t P x z ∧ At P z.pc after ∧ z.pc = before.length+69 ∧
      z.time ≤ x.time + feeAt before.length (cvpBits B t).length ∧
      ∀ fuel, run P (ticks m n+fuel) x = run P fuel z := by
  intro P
  have here : At P x.pc (code x.pc) := by
    rw [pc]
    exact PublicCopy.placed_append before after code
  obtain ⟨z, h⟩ := phase_placed entry live here
  have last := (At.self P).right
  rw [List.length_append, code_length, Nat.zero_add] at last
  refine ⟨z, h, ?_, ?_, ?_, h.resume⟩
  · rw [h.pc, pc]; exact last
  · rw [h.pc, pc]
  · rw [← pc]; exact h.time

/-- The first state and complete return state can be fixed independently
of any appended solver, even one containing random instructions. -/
theorem uniform (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q) :
    let xs := cvpBits B t
    let k := totalTicks c m n xs.length
    ∃ x z, Client c B t (fixed c) x z ∧
      ∀ H, At H 0 (fixed c) →
        (∀ i ≤ k, execute H xs i = execute (fixed c) xs i) ∧
        execute H xs k = PMF.pure z ∧ ∀ fuel, execute H xs (k+fuel) = run H fuel z := by
  intro xs k
  obtain ⟨x, z, h⟩ := fixed_placed B t schedule (At.self (fixed c))
  refine ⟨x, z, h, ?_⟩
  intro H here
  have eq (i : ℕ) (hi : i ≤ k) : execute H xs i = execute (fixed c) xs i :=
    Input.run_extension h.law h.live here hi
  have law := (eq k le_rfl).trans h.law
  exact ⟨eq, law, Input.continue_run law⟩

/-- Compose with the real input program, starting at zero, with no
assumptions about the starting memory other than the public bit image. -/
theorem fixed_run (rest : Program) (B : Basis m n) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) :
    let P := fixed c ++ rest
    let xs := cvpBits B t
    let k := totalTicks c m n xs.length
    ∃ x z, Client c B t P x z ∧
      execute P xs (SafeStart.fixedTicks c m n xs.length) = PMF.pure x ∧
      Ports.Loaded c B t x ∧ execute P xs k = PMF.pure z ∧
      z.pc = 261 ∧ z.halted = false ∧ At P z.pc rest ∧
      k ≤ 64*xs.length+153 ∧ z.time ≤ budget c xs.length ∧
      WellFormed z ∧ z.peak ≤ budget c xs.length ∧
      ∀ fuel, execute P xs (k+fuel) = run P fuel z := by
  intro P xs k
  obtain ⟨x, z, h⟩ := fixed_placed B t schedule (At.self P).left
  have here := (At.self P).right
  rw [fixed_length, Nat.zero_add, ← h.pc] at here
  have mem : z ∈ (execute P xs k).support := by rw [h.law]; simp
  obtain ⟨_, steps, time, well, peak, _⟩ := h.prefix_bounds le_rfl mem
  exact ⟨x, z, h, h.load, h.loaded, h.law, h.pc, h.live, here, steps, time, well, peak, h.resume⟩

/-- Continue with an ordinary Runs certificate on the same host, using
the actual remaining fuel. The continuation may choose its own window. -/
theorem Placed.then_runs {W : Window} {E : Finset ℕ} {tail : Text} {post : Memory → Prop}
    (h : Placed c B t P x z)
    (here : At P z.pc (fragment ctl (lowered tail) z.pc))
    (cert : Runs W tail z.mem d E post) :
    ∃ k y, k ≤ d ∧ run P (ticks m n+k) x = PMF.pure y ∧ post y.mem ∧
      y.pc = z.pc+(lowered tail).size ∧ y.halted = false ∧
      y.time ≤ x.time + feeAt x.pc (cvpBits B t).length +
        W.unit (z.pc+(lowered tail).size)*d ∧
      WritePrefix P x (ticks m n+k) (writes (x.mem 206).toNat (m*n+m) ∪ E) ∧
      ∀ fuel, run P (ticks m n+k+fuel) x = run P fuel y := by
  obtain ⟨u, k, steps, hk, result, _, pre⟩ := cert
  obtain ⟨y, mem, pc, live, host⟩ := steps z rfl
  have span := host P h.live here _ le_rfl
  have law := (h.resume k).trans span.run
  have first := h.prefixIn P x rfl h.exec.start h.exec.here
  refine ⟨k, y, hk, law, mem.symm ▸ result, pc, live h.live, ?_,
    writePrefix_append h.law (writePrefix_mono first Finset.subset_union_left)
      (writePrefix_mono (pre P z rfl h.live here) Finset.subset_union_right),
    Input.continue_run law⟩
  exact span.time.trans (Nat.add_le_add h.time (Nat.mul_le_mul_left _ hk))

/-- Place this phase before a body inside the actual public linker.
The continuation starts before the linker's writeback code. -/
theorem ports_client (rest : Program) (B : Basis m n) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) :
    let body := code 192 ++ rest
    let P := Ports.image c body
    ∃ x z, Client c B t P x z ∧ At P z.pc rest ∧
      At P (z.pc+rest.length) (PublicCopy.writebackCode (z.pc+rest.length)) := by
  intro body P
  have place : At P 0 (fixed c) := by
    have eq : P = fixed c ++ (rest ++ PublicCopy.writebackCode (192+body.length)) := by
      simp only [P, Ports.image, body, fixed, List.append_assoc]
    rw [eq]
    exact (LinftySVP.Algorithm.Structured.At.self _).left
  obtain ⟨x, z, h⟩ := fixed_placed B t schedule place
  obtain ⟨main, last⟩ := Ports.suffix c body
  have next := main.right
  rw [code_length] at next
  have pc : 192+body.length = z.pc+rest.length := by
    rw [h.pc, show body.length = 69+rest.length by unfold body; rw [List.length_append,
      code_length]]
    omega
  rw [pc] at last
  exact ⟨x, z, h, by rw [h.pc]; exact next, last⟩

theorem prepend_refinement {body : Program} {μ : PMF (PublicCopy.Return n)}
    {ν : PMF (Spec.Coeff n)} (loaded : Ports.Loaded c B t x)
    (h : Placed c B t (Ports.image c body) x z) (tail : Ports.Refines c body z d ν μ) :
    Ports.Refines c body x (fee (cvpBits B t).length+d) ν
      (μ.map (Flow.Exit.after (ticks m n))) := by
  refine ⟨h.prepend tail.machine, ?_, ?_⟩
  · rw [PMF.map_comp]; exact tail.result
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    obtain ⟨pc, live, w, p, ready, spent⟩ := tail.all _ hb
    exact ⟨pc, live, w, p, ready, spent.trans
      ((Nat.add_le_add_right (h.time_public loaded.pc) d).trans_eq (Nat.add_assoc ..))⟩

#print axioms phase_append
#print axioms uniform
#print axioms fixed_run
#print axioms Placed.then_runs
#print axioms ports_client
#print axioms prepend_refinement
end CVPRelease.ColumnRAM
