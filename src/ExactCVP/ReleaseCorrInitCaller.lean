import ExactCVP.ReleaseCorrInitFrame

/-! # Direct sequential composition with the cap-preserving correction caller -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open CVP.FixedMoves (correct walk)
open CVP.ResidentFuel (result)
open CVP.ResidentRound (point)
open CVP.ResidentPack (coeffWidth)

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

variable {W : Window} {text : Text} {E : Finset ℕ} {log : Log} {j : ℕ}

/-- The caller bound at its actual entry address. -/
def callTime (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (pc : ℕ) :=
  let N := count us
  Correction.timeBound m n N p.cap (Spec.cvpBits B t).length (coeffWidth c us)
    (Correction.addressLength pc m n N (p.layout N n) (p.cp N n) (p.up n))

/-- One upstream execution and its sharper write prefix. -/
structure Invocation (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (P : Program) (s : State) (k : ℕ)
    (z : State) : Prop where
  entry : Installed p B t c us s.mem
  call : Correction.Execution P s B t c us (p.layout (count us) n) p.base
    (p.cp (count us) n) (p.up n) p.cap k z
    (Correction.extent m n (count us) (p.layout (count us) n) (p.cp (count us) n) (p.up n))
    (Spec.cvpBits B t).length (coeffWidth c us)
    (Correction.addressLength s.pc m n (count us) (p.layout (count us) n)
      (p.cp (count us) n) (p.up n))
  writes : WritePrefix P s k (callerWrites p.base (count us) (p.cp (count us) n+n))

theorem invoke (h : Installed p B t c us s.mem) (live : s.halted = false)
    (place : At P s.pc (Correction.caller s.pc)) :
    ∃ k z, Invocation p B t c us P s k z := by
  obtain ⟨k, z, call⟩ := Correction.run_caller place live h.ready h.room h.cap
  exact ⟨k, z, h, call, caller_writes place live h.ready h.room call.segments⟩

namespace Invocation

variable (r : Invocation p B t c us P s k z)
include r

theorem next : Installed p B t (walk B t us c p.cap) us z.mem :=
  ⟨r.entry.space, r.call.next, r.call.permanent, r.entry.room⟩

/-- The final point exists even if the budget runs out before confirmation. -/
theorem rejected : z.mem 3 = -1 ↔ (correct B t us p.cap c).1 = none := by
  rw [r.call.tag]
  split <;> simp_all

theorem accepted (y : Fin n → ℤ) :
    (correct B t us p.cap c).1 = some y ↔ z.mem 3 = 0 ∧ point n (p.cp (count us) n) z.mem = y := by
  rw [← r.call.outcome, result]
  split <;> simp_all

theorem failure (fail : (correct B t us p.cap c).1 = none) :
    z.mem 3 = -1 ∧ result n (p.cp (count us) n) z.mem = none ∧
    z.mem (p.desc (count us)+8) = 0 ∧ point n (p.cp (count us) n) z.mem = walk B t us c p.cap := by
  refine ⟨r.rejected.mpr fail, r.call.outcome.trans fail, r.call.remaining.trans ?_, r.call.current⟩
  obtain ⟨_, _, _, status⟩ := CVP.FixedMoves.correct_spec B t us c p.cap
  rcases status with ⟨_, eq⟩ | ⟨_, _, eq⟩
  · simp [eq]
  · simp [eq] at fail

theorem retained (le : j ≤ k) (hv : v ∈ (run P j s).support) (a : ℕ) (lo : 30 ≤ a)
    (out : a < p.base ∨ (p.desc (count us) ≤ a ∧ a < p.desc (count us)+8) ∨
      p.cp (count us) n+n ≤ a) : v.mem a = s.mem a := by
  have hi := r.entry.space.bounds
  apply r.writes.frame _ le v hv
  rw [mem_callerWrites]
  unfold Config.desc at hi out
  omega

end Invocation

/-- The front end and caller execute in the same host, with the exact
intermediate state v. Both clocks pass through unchanged by composition. -/
structure Launched (W : Window) (text : Text) (j : ℕ) (E : Finset ℕ) (log : Log)
    (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (P : Program) (s v : State)
    (k : ℕ) (z : State) : Prop where
  front : Placed W text j E log (Installed p B t c us) P s v
  second : Invocation p B t c us P v k z

theorem Placed.invoke (r : Placed W text j E log (Installed p B t c us) P s v)
    (place : At P (s.pc+(lowered text).size) (Correction.caller (s.pc+(lowered text).size))) :
    ∃ k z, Launched W text j E log p B t c us P s v k z := by
  rw [← r.pc] at place
  obtain ⟨k, z, call⟩ := CorrInit.invoke r.output r.live place
  exact ⟨k, z, r, call⟩

namespace Launched

variable (r : Launched W text j E log p B t c us P s v k z)
include r

theorem law : run P (j+k) s = PMF.pure z :=
  (r.front.resume _).trans r.second.call.law

theorem resume (d : ℕ) : run P (j+k+d) s = run P d z := Input.continue_run r.law d

theorem pc : z.pc = s.pc + (lowered text).size + 132 := by
  rw [r.second.call.pc, r.front.pc]

theorem next : Installed p B t (walk B t us c p.cap) us z.mem := r.second.next

theorem tag : z.mem 3 = if (correct B t us p.cap c).1 = none then -1 else 0 := r.second.call.tag

theorem outcome : result n (p.cp (count us) n) z.mem = (correct B t us p.cap c).1 :=
  r.second.call.outcome

theorem steps : j+k ≤ j + (Correction.scans m n (count us) p.cap + 12) :=
  Nat.add_le_add_left r.second.call.steps _

theorem time : z.time ≤ s.time + charge W text s.pc j +
    callTime p B t c us (s.pc + (lowered text).size) := by
  rw [← r.front.pc]
  exact r.second.call.time.trans (Nat.add_le_add_right r.front.time _)

theorem peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  have supp : z ∈ (run P k v).support := by rw [r.second.call.law]; simp
  have start : v ∈ (run P j s).support := by rw [r.front.law]; simp
  have := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P k v z r.front.well supp
  have := (FasterSVP.RAM.run_mono P k v z supp).1
  have := (FasterSVP.RAM.run_mono P j s v start).1
  have := r.front.peak
  omega

theorem writes : WritePrefix P s (j+k)
    (E ∪ callerWrites p.base (count us) (p.cp (count us) n+n)) :=
  writePrefix_append r.front.law (writePrefix_mono r.front.writes Finset.subset_union_left)
    (writePrefix_mono r.second.writes Finset.subset_union_right)

theorem frame : SameOutside (E ∪ callerWrites p.base (count us) (p.cp (count us) n+n))
    s.mem z.mem := r.writes.frame _ le_rfl z (by rw [r.law]; simp)

theorem addresses :
    PrefixBounds P s (j+k)
      (max W.hi (Correction.extent m n (count us) (p.layout (count us) n)
        (p.cp (count us) n) (p.up n)))
      (charge W text s.pc j + callTime p B t c us (s.pc+(lowered text).size)) := by
  apply Correction.prefix_of_access
  rw [← r.front.pc]
  have paid := Correction.paid_access r.second.call.law r.second.call.addresses
    (show z.time ≤ v.time + callTime p B t c us v.pc from r.second.call.time)
  exact Correction.append_access r.front.law
    (fun a ha y hy live i get => (r.front.operands a ha y hy live i get).mono
      (le_max_left ..) (Nat.le_add_right ..))
    (fun a ha y hy live i get => (paid a ha y hy live i get).mono
      (le_max_right ..) (Nat.le_add_left ..))

end Launched

#print axioms invoke
#print axioms Placed.invoke
#print axioms Invocation.failure
#print axioms Launched.law
#print axioms Launched.time
#print axioms Launched.peak
#print axioms Launched.addresses

end CVPRelease.CorrInit
