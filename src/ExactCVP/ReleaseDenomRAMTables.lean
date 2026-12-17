import ExactCVP.ReleaseDenomRAMSpace
import ExactCVP.ReleaseDenomRAMPublic

/-! # A single consecutive table for both placements -/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis fractions rows cvpBits)
open CVPBase.Distance (denominator clear)
open Edge (ExactRun)

variable {r n s dst p : ℕ} {B : Basis r n} {t : Fin r → ℚ}
  {m u : Memory} {W : Window} {P : Program} {x z : State}

/-- The last slice is the target. Exactly one translate contributes to it
under a placement, including the case in which both are zero. -/
def packed (C : Twice.Cleared r n) : List ℤ :=
  rows C.matrix ++ List.ofFn fun i => C.first i + C.second i

theorem packed_eq {t₁ t₂ : Fin r → ℚ} (place : Twice.Placement t t₁ t₂) (B : Basis r n) :
    List.ofFn (scaled (pairs B t)) = packed (Twice.prepare B t t₁ t₂) := by
  have eq : scaled (pairs B t) = fun i => clear (Twice.inputDen B t) (flatRats B t i) :=
    funext (public_scaled B t)
  rw [eq, List.ofFn_comp' (flatRats B t) (clear _), flat_order, List.map_append]
  rcases place with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [packed, Twice.prepare, rows, List.map_flatten, Function.comp_def, clear]

theorem Written.packed_at (h : Written s dst (pairs B t) m)
    {t₁ t₂ : Fin r → ℚ} (place : Twice.Placement t t₁ t₂) :
    WordsAt m dst (packed (Twice.prepare B t t₁ t₂)) := by
  rw [← packed_eq place]
  exact h.words

/-- Uniform per-entry bounds require no width bound on either dimension
field. The high-memory kernel never reads those two fields. -/
theorem pairs_fit {w : ℕ}
    (matrix : ∀ i j, bits (B i j).num ≤ w ∧ (B i j).den.size ≤ w)
    (target : ∀ i, bits (t i).num ≤ w ∧ (t i).den.size ≤ w) :
    Fits w (pairs B t) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [pairs, flatRats, Fin.append_left]
    exact matrix i.divNat i.modNat
  · simp only [pairs, target_index]
    exact target i

/-- Both translations share this postcondition and this physical state. -/
structure Shared (B : Basis r n) (t : Fin r → ℚ) (s dst : ℕ) (u : Memory) : Prop where
  written : Written s dst (pairs B t) u
  prepared : Prepared B t dst u
  preserved : WordsAt u s ((Input.fields B t).drop 2)
  table : ∀ t₁ t₂, Twice.Placement t t₁ t₂ → WordsAt u dst (packed (Twice.prepare B t t₁ t₂))

theorem shared_of_frame (lay : Layout W s dst (r*n+r))
    (data : WordsAt m s ((Input.fields B t).drop 2))
    (fr : SameOutside (footprint dst (r*n+r)) m u)
    (out : Written s dst (pairs B t) u) : Shared B t s dst u := by
  refine ⟨out, out.prepared, fun i => ?_, fun _ _ h => out.packed_at h⟩
  have lt := i.isLt.trans_eq (after_length B t)
  exact (fr.mono footprint_subset _ (lay.free (by omega) (by omega))).trans (data i)

/-- Pass the source pair widths directly to the fixed-text kernel. -/
theorem twice_run {w : ℕ} (lay : Layout W s dst (r*n+r))
    (args : Args s dst (r*n+r) m) (data : WordsAt m s ((Input.fields B t).drop 2))
    (matrix : ∀ i j, bits (B i j).num ≤ w ∧ (B i j).den.size ≤ w)
    (target : ∀ i, bits (t i).num ≤ w ∧ (t i).den.size ≤ w)
    (width : (r*n+r)*w ≤ W.width) :
    Runs W denomText m (ticks (r*n+r)) (footprint dst (r*n+r)) (Shared B t s dst) := by
  apply (kernel_run lay (parsed_ready args data) (pairs_fit matrix target) width).result
  exact fun _ => shared_of_frame lay data

/-- A wire-length bound, independent of the largest per-slot width. -/
theorem twice_wire_run (lay : Layout W s dst (r*n+r)) (args : Args s dst (r*n+r) m)
    (data : WordsAt m s ((Input.fields B t).drop 2))
    (width : (cvpBits B t).length ≤ W.width) :
    Runs W denomText m (ticks (r*n+r)) (footprint dst (r*n+r)) (Shared B t s dst) := by
  obtain ⟨_, path, out⟩ := kernel_exact lay (parsed_ready args data) (wire_env B t width)
  exact path.runs (shared_of_frame lay data path.frame out)

/-- Place the shared kernel with no caller-supplied width. Only the actual
wire and the address lengths enter its charge and temporary bound. -/
theorem twice_placed (src : 257 < s) (dest : 257 < dst)
    (sep : Disjoint (rg s (2*(r*n+r))) (rg dst (r*n+r)))
    (args : Args s dst (r*n+r) x.mem) (data : WordsAt x.mem s ((Input.fields B t).drop 2))
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    let l := r*n+r
    let N := (cvpBits B t).length
    let hi := max (s+2*l) (dst+l)
    ∃ z, Placed (window hi N) P x z s dst (pairs B t) ∧ Shared B t s dst z.mem ∧
      Billed P x z (ticks l) ∧ z.time ≤ x.time + charge hi (x.pc+30) N l ∧
      (∀ a, Hit P x (ticks l) a ↔ a ∈ footprint dst l) ∧
      (∀ k ≤ ticks l, ∀ v ∈ (run P k x).support,
        SameOutside (footprint dst l) x.mem v.mem ∧
        ∀ a, v.mem a = x.mem a ∨ bits (v.mem a) ≤ max N (addressBits hi)) ∧
      ∀ fuel, run P (ticks l + fuel) x = run P fuel z := by
  intro l N hi
  have lay : Layout (window hi N) s dst l := ⟨src,dest,le_max_left ..,le_max_right ..,sep⟩
  have input := parsed_ready args data
  obtain ⟨z, path, _, time⟩ := public_placed lay args data le_rfl live here
  have pre := prefix_exact lay input P x rfl live here
  have events := writes_recorded src dest sep input P x rfl live here
  have small := journal_small (s := s) (dst := dst) (b := max N (addressBits hi)) (pairs B t)
    ((public_payload B t).trans (le_max_left ..))
    ((Nat.size_le_size (le_max_left ..)).trans (le_max_right ..))
    ((Nat.size_le_size (le_max_right ..)).trans (le_max_right ..))
  have bill := events.billed (y := z) (by rw [journal_length]; exact path.law)
  rw [journal_length] at bill
  refine ⟨z, path, shared_of_frame lay data (pre.frame _ le_rfl _ path.member) path.result,
    bill, time, hits_iff lay input live here, ?_, path.resume⟩
  exact fun _ hk _ hv => ⟨pre.frame _ hk _ hv,
    events.word_at small (by rw [journal_length]; exact hk) hv⟩

#print axioms packed
#print axioms packed_eq
#print axioms twice_run
#print axioms twice_wire_run
#print axioms twice_placed

end CVPRelease.DenomRAM
