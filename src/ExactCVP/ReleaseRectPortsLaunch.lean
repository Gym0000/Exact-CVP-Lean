import ExactCVP.ReleaseRectPortsLaw

/-!
# Contiguous placement for callers that have already saved their low words

The standalone adapter returns at offset 15. The optional image here
continues directly into the existing rectangular program. Preservation
of the low caller bank is asserted only up to the adapter's return.
-/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open RecoverRows (Answer)
open Twice (prepare pairsLaw)
open Spec (Basis)

open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}
variable {x : Sources} {F G r j : ℕ} {A : IntTable q n} {Y : IntTable v n}
  {ids : Pairs r q} {ps raw : List (Pair n)} {ys : List (Coeff n)}
  {d : Coeff n} {all : Pairs raw.length q} {B : GroupSlice.Bases}
variable {plan : Schedule} {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ} {w : State}
  {M : Basis m n} {target left right : Fin m → ℚ}
  {ν : PMF (Exit (Answer a b v n))}

def program (pc : ℕ) (Z : Program) : Program :=
  code pc ++ RectSetup.program (pc+15) Z

theorem program_length (pc : ℕ) (Z : Program) :
    (program pc Z).length = 1085 + 16 * Z.length := by
  rw [program, List.length_append, length, RectSetup.program_length]
  omega

theorem handoff (e : Live p C D R h t.mem) (running : t.halted = false)
    (here : Guest.Placed H t.pc (program t.pc Z)) :
    ∃ y, Return H p C D R h t y ∧ Guest.Placed H y.pc (RectSetup.program y.pc Z) := by
  unfold program at here
  obtain ⟨y, ret⟩ := placed e running (Compile.placed_left here)
  have next := Compile.placed_right here
  rw [length] at next
  exact ⟨y, ret, by rw [ret.physical.pc]; exact next⟩

/-- The adapter and the rectangular call are charged in a single host.
The distribution includes the ticks of the adapter. -/
structure Launch (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (p : Bank) (C : Cleared m n) (D : RecoverRows.Arrays n a b q)
    (R : Twice.Tables n a b v) (h : Coeff n) (t : State)
    (ν : PMF (Exit (Answer a b v n))) : Prop where
  trace : ∃ y μ, Return H p C D R h t y ∧ Joint H Z T plan K p C D R h y μ ∧
    ν = μ.map (Exit.after ticks)
  segment : Segment H t (ticks + RectSetup.totalTicks plan K p n a b v m
    (RectSetup.rowWidth C R h) (t.pc+15) Z.length) ν
  joint : ν.map (fun e => observe n e.state.mem) =
    (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map
      (fun i => decoded D (RecoverRows.answer R h i))
  paid : ∀ e ∈ ν.support,
    e.state.time ≤ t.time + fee p n a b v m t.pc +
      RectSetup.totalTime plan K p n a b v m q (RectSetup.rowWidth C R h)
        (RectSetup.coeffWidth D R h) (t.pc+15) Z ∧
    e.state.peak ≤ t.peak + 2*(e.state.time-t.time)

theorem prepend (well : WellFormed t) (ret : Return H p C D R h t y)
    (part : Joint H Z T plan K p C D R h y ν) :
    Launch H Z T plan K p C D R h t (ν.map (Exit.after ticks)) := by
  have seg := part.complete.physical.prepend ret.run_eq
  rw [ret.physical.pc] at seg
  refine ⟨⟨y, ν, ret, part, rfl⟩, seg, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact part.observed
  intro e he
  refine ⟨?_, peak_le_initial_plus_twice_elapsed H _ t e.state well (seg.physical e he)⟩
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  have paid := (part.complete.paid u hu).1
  rw [ret.physical.pc] at paid
  exact paid.trans (Nat.add_le_add_right ret.time _)

/-- Contiguous variant of the later call, with an exact breakpoint at
which the caller can instead take the standalone return. -/
theorem execute_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (M : Basis m n) (target left right : Fin m → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (pos : 0 < ps.length) (hy : 0 < ys.length)
    (running : t.halted = false) (well : WellFormed t)
    (here : Guest.Placed H t.pc (program t.pc Z)) :
    let C := prepare M target left right
    let R := RectSetup.rectangle C h ps ys pos hy
    ∀ {D : RecoverRows.Arrays n (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length q},
      Live p C D R h t.mem →
      ∃ ν, Launch H Z T plan K p C D R h t ν ∧
        ν.map (fun e => some (RecoverRows.read p.decoder n e.state.mem)) =
          pairsLaw M h target left right (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  intro C R D e
  obtain ⟨y, ret, next⟩ := handoff e running here
  obtain ⟨_, ν, joint, law⟩ := later_pairs fit calls rate M target left right h ps ys pos hy
    ret.physical.live (ret.paid.well well) next ret (fun _ _ _ => rfl) (fun _ _ => rfl)
    ret.raw.clean
  refine ⟨_, prepend well ret joint, ?_⟩
  rw [PMF.map_comp]
  exact law

/-- From a real extraction and its two passes to the complete search
and decoder. No post-extraction array, count or ID premise is needed. -/
theorem extracted_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (o : DualDedup.Extracted W B F j raw d (prepare M target left right) A h all s t.mem)
    (hy : 0 < ys.length) (old : Resident x G (prepare M target left right) A ys.get h s)
    (le : G ≤ F) (sep : Between G F B (GroupSlice.positions raw d).length m)
    (tail : Guest.Clean (finish F (GroupSlice.positions raw d).length m) s)
    (running : t.halted = false) (well : WellFormed t)
    (here : Guest.Placed H t.pc (program t.pc Z)) :
    let C := prepare M target left right
    let ps := selectPairs raw d
    let loc := bank x F (GroupSlice.positions raw d).length m
    let R := RectSetup.rectangle C h ps ys o.positive hy
    let D := o.result.arrays
    R.Compatible ∧ ∃ ν, Launch H Z T plan K loc C D R h t ν ∧
      ν.map (fun e => some (RecoverRows.read loc.decoder n e.state.mem)) =
        pairsLaw M h target left right (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  obtain ⟨ok, e⟩ := from_extracted o hy old le sep tail
  exact ⟨ok, execute_pairs fit calls rate M target left right h _ ys o.positive hy
    running well here e⟩

#print axioms program
#print axioms program_length
#print axioms handoff
#print axioms prepend
#print axioms execute_pairs
#print axioms extracted_pairs

end CVPRelease.RectPorts
