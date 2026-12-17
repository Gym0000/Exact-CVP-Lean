import ExactCVP.ReleaseCorrFrameTrace

/-! # The sharp write prefix of an existing caller execution -/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Memory State Program run space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib.Compose (writePrefix_mono writePrefix_append)
open CVPBase.Distance.Rows (Layout)
open CVP.ResidentPack (coeffWidth)
open Correction (count Ready Execution Called Leg caller code part writes part_eq
  extent addressLength timeBound Uniform)

variable {m n base cp up cap k D g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {P : Program} {s z : State} {u : Memory}

/-- Use the actual Text prefix of each transfer at its own PC. -/
private theorem leg_prefix {load : Bool} {N off : ℕ}
    (r : Leg P s load base N cap cp off k z) (live : s.halted = false)
    (place : At P s.pc (part load off)) (port : off = 8 ∨ off = 9) (n dst : ℕ) :
    WritePrefix P s k (footprint base N n dst cp) := by
  rw [part_eq load off s.pc] at place
  apply writePrefix_mono (r.localWrites P s rfl live place)
  intro d hd
  simp only [writes, Finset.mem_insert, Finset.mem_singleton] at hd
  simp only [footprint, Finset.mem_insert, mem_body]
  split at hd <;> omega

/-- Refine all four actual segments. Their clocks and intermediate states
come from the supplied call. No extra cap or operand bound is needed. -/
theorem called_prefix (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (r : Called P s B t c us l base cp up cap k z) :
    WritePrefix P s k (footprint base (count us) n l.coeff cp) := by
  obtain ⟨a, x, b, y, d, w, f, rfl, save, refill, body, restore⟩ := r
  have fillAt : At P x.pc (part false 8) := by
    rw [save.pc]; exact place.left.right.left
  have bodyAt : At P y.pc (code y.pc) := by
    rw [refill.pc, save.pc]; exact place.left.right.right
  have lastAt : At P w.pc (part true 9) := by
    rw [body.pc, refill.pc, save.pc]
    have last := place.right
    rw [List.length_append, Correction.once_length] at last
    exact last
  have ready := refill.ready (save.ready h (by decide) room) le_rfl (by omega)
  rw [Nat.add_assoc, Nat.add_assoc]
  exact writePrefix_append save.span.run
    (leg_prefix save live place.left.left (.inr rfl) n l.coeff)
    (writePrefix_append refill.span.run (leg_prefix refill save.live fillAt (.inl rfl) n l.coeff)
      (writePrefix_append body.law
        (writePrefix_mono (body_prefix bodyAt ready body) (Finset.subset_insert ..))
        (leg_prefix restore body.live lastAt (.inr rfl) n l.coeff)))

/-- All original results and real resource bounds, with a smaller write set. -/
structure Framed (P : Program) (s : State) (B : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin m → ℚ) (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (l : Layout)
    (base cp up cap k : ℕ) (z : State) (D g v A : ℕ) : Prop
    extends Execution P s B t c us l base cp up cap k z D g v A where
  writePrefix : WritePrefix P s k (footprint base (count us) n l.coeff cp)

/-- Same host, clocks, result, and size witnesses as the given execution. -/
theorem strengthen (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (r : Execution P s B t c us l base cp up cap k z D g v A) :
    Framed P s B t c us l base cp up cap k z D g v A :=
  ⟨r, called_prefix place live h room r.segments⟩

/-- The resource parameters used by the original public caller theorem. -/
abbrev Call (P : Program) (s : State) (B : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin m → ℚ) (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (l : Layout)
    (base cp up cap k : ℕ) (z : State) :=
  Framed P s B t c us l base cp up cap k z
    (extent m n (count us) l cp up) (Spec.cvpBits B t).length (coeffWidth c us)
    (addressLength s.pc m n (count us) l cp up)

/-- Construct the strengthened execution under exactly the caller hypotheses. -/
theorem run_caller (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) :
    ∃ k z, Call P s B t c us l base cp up cap k z := by
  obtain ⟨k, z, r⟩ := Correction.run_caller place live h room reg
  exact ⟨k, z, strengthen place live h room r⟩

/-- One duration and return memory work across arbitrary placements,
initial clocks, and host continuations. -/
theorem addressable (h : Ready B t c us l base cp up u)
    (room : base+count us+9 < l.coeff) (reg : u 28 = ↑cap) :
    ∃ k out, Uniform caller u (fun P s => Call P s B t c us l base cp up cap) k out := by
  obtain ⟨k, out, all⟩ := Correction.caller_addressable h room reg
  refine ⟨k, out, fun s mem live => ?_⟩
  obtain ⟨z, data, hosts⟩ := all s mem live
  have ready : Ready B t c us l base cp up s.mem := mem.symm ▸ h
  exact ⟨z, data, fun Q place => strengthen place live ready room
    ((hosts Q place).execution ready (Correction.wire_words B t) le_rfl le_rfl le_rfl)⟩

namespace Framed

variable (r : Framed P s B t c us l base cp up cap k z D g v A)
include r

theorem during {j : ℕ} {y : State} (le : j ≤ k) (hy : y ∈ (run P j s).support) :
    y.halted = false ∧ s.time ≤ y.time ∧ y.time ≤ s.time + timeBound m n (count us) cap g v A ∧
    y.peak ≤ max s.peak (space s.mem) + 2*timeBound m n (count us) cap g v A ∧
    SameOutside (footprint base (count us) n l.coeff cp) s.mem y.mem := by
  obtain ⟨go, start, time, peak, _⟩ := r.toExecution.during le hy
  exact ⟨go, start, time, peak, r.writePrefix.frame j le y hy⟩

/-- All live headers and prior data survive, even at intermediate clocks. -/
theorem gap {j : ℕ} {y : State} (le : j ≤ k) (hy : y ∈ (run P j s).support)
    (i : ℕ) (lo : 30 ≤ i) (hi : i < base) : y.mem i = s.mem i :=
  r.writePrefix.frame j le y hy i (gap_outside r.next lo hi)

/-- Tight final frame, including the saved descriptor and any padding. -/
theorem outside : SameOutside (footprint base (count us) n l.coeff cp) s.mem z.mem :=
  r.writePrefix.frame k le_rfl z (by rw [r.law]; simp)

theorem final_gap (i : ℕ) (lo : 30 ≤ i) (hi : i < base) : z.mem i = s.mem i :=
  r.outside i (gap_outside r.next lo hi)

end Framed
end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.called_prefix
#print axioms CVPRelease.CorrFrame.strengthen
#print axioms CVPRelease.CorrFrame.run_caller
#print axioms CVPRelease.CorrFrame.addressable
#print axioms CVPRelease.CorrFrame.Framed.during
#print axioms CVPRelease.CorrFrame.Framed.gap
