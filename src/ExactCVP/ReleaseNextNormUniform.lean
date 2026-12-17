import ExactCVP.ReleaseNextNormReentry

/-!
# One charge window from the original input for every subsequent call

A single address bound, scalar envelope and step budget work for the raw
initial entry and all canonical entries. The list is used to state and
bound the calls, never as input to the machine.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open Spine (Frame Fits plan)
open WindowStep (inputBits ceiling dataBudget)
open CVPBase (gsLengthSq_nonneg)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {b F : ℕ} {f : Frame n} {initial : ℚ}

def shared (a n F : ℕ) : Window :=
  ⟨258, ceiling a n 0, dataBudget F (ScalarBounds.bits n), by decide⟩

theorem shared_room (a : ℕ) (hh : h ≤ n) (fit : inputBits C p ≤ F) :
    Room (shared a n F) a h C p (workingBits n F) := by
  refine ⟨?_, Nat.le_refl _, allowance_le fit h⟩
  change ceiling a n h ≤ ceiling a n 0
  apply max_le_max le_rfl
  simp only [PickScan.cells, PickScan.Arrays.num, PickScan.Arrays.den, WindowStep.descriptor,
    Nat.mul_one, Nat.sub_zero]
  omega

theorem shared_fee (a n L F : ℕ) :
    (shared a n F).unit L * stepBudget n F ≤ fee a n L F := by
  rw [← ReverseRAM.charge_unit]
  have addr := WindowStep.addr_bound a n 0 L (Nat.zero_le _)
  unfold fee ReverseRAM.charge
  apply Nat.mul_le_mul _ (Nat.le_refl _)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add_left addr (dataBudget F (ScalarBounds.bits n))) 3) 2)

/-- The physical contract of one frame. Its charge, the ABI and the
state of the subsequent projected call are all on the same return path. -/
structure FrameCall (sq : Fin n → ℚ) (initial : ℚ) (C : Cache n) (b : ℕ)
    (f : Frame n) (p : Fraction) : Prop where
  width : inputBits C p ≤ entryBits C b
  duration : fuel C f.start p (f.data sq) f.variance ≤ stepBudget n (entryBits C b)
  runs : ∀ a, 257 ≤ a → ∀ u, Input a f.start C p u →
    Runs (shared a n (entryBits C b)) text u (stepBudget n (entryBits C b)) writes
      (fun v => Output a f.start C p (f.data sq) f.variance u v ∧ Handoff sq initial C b f u v)
  call : ∀ a, 257 ≤ a → ∀ entry : State, Input a f.start C p entry.mem → entry.halted = false →
    ∃ z, Handoff sq initial C b f entry.mem z.mem ∧
    ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+191 ≤ L →
      Placed a f.start C p (f.data sq) f.variance P entry z L ∧
      Budget a f.start C p P entry z (fuel C f.start p (f.data sq) f.variance) L (entryBits C b)

theorem frame_call (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (pos : 0 < initial)
    (len : ∀ j, Fits b (gsLengthSq A j)) (seed : Fits b initial)
    (mem : f ∈ plan (gsLengthSq A) initial n)
    (val : (p.num : ℚ) / p.den = f.variance)
    (fit : inputBits (cache D X y) p ≤ entryBits (cache D X y) b) :
    FrameCall (gsLengthSq A) initial (cache D X y) b f p := by
  have nonneg := gsLengthSq_nonneg A
  have ctx := (Spine.plan_trace (le_refl n) nonneg pos).context f mem
  have time := (fuel_le hn (cache D X y) f.start p (f.data (gsLengthSq A)) f.variance).trans
    (steps_bound fit _)
  refine ⟨fit, time, fun a high u x => ?_, fun a high entry x live => ?_⟩
  · obtain ⟨v, path, out, fr, pre⟩ := exact_run (shared_room a ctx.bounded fit)
      rep full hn high ctx.bounded ctx.positive val x
    exact ⟨v, _, path, time, ⟨out, handoff hn nonneg pos len seed mem out⟩, fr, pre⟩
  · obtain ⟨z, out, go⟩ := placed rep full hn high ctx.bounded ctx.positive val x live
    exact ⟨z, handoff hn nonneg pos len seed mem out, fun P code L lim =>
      ⟨go P code L lim, (go P code L lim).budget _ fit⟩⟩

/-- No hypotheses about widths, candidate indices, selected arms or reachability
certificates are required to obtain the whole family of one-step interfaces.
The mathematical plan includes its terminal frame. -/
theorem plan_interface (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (pos : 0 < initial) (val : (p.num : ℚ) / p.den = initial) :
    let C := cache D X y
    let sq := gsLengthSq A
    let fs := plan sq initial n
    let F := inputBits C p
    let b := 3*F
    0 < fs.length ∧ fs.length ≤ n+1 ∧ Spine.Trace sq n fs ∧
    entryBits C b = 3*F + n*Spine.growth n ∧
    FrameCall sq initial C b (Spine.call sq 0 initial n) p ∧
    ∀ f ∈ fs, FrameCall sq initial C b f (pack f.variance) := by
  intro C sq fs F b
  have seed := seed_variance C pos val
  have len := seed_lengths rep full p
  have nonneg := gsLengthSq_nonneg A
  have trace := Spine.plan_trace (le_refl n) nonneg pos
  have first : Spine.call sq 0 initial n ∈ fs := by
    obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp (Spine.head_plan sq initial n)
    rw [show fs = _ from eq]
    exact List.mem_cons_self
  refine ⟨(Spine.length_plan ..).1, (Spine.length_plan ..).2, trace, entryBits_seed C p,
    frame_call rep full hn pos len seed first val ?_, fun f mem => ?_⟩
  · rw [show b = 3*inputBits (cache D X y) p from rfl, entryBits_seed]
    omega
  · have width := (Spine.plan_bits (le_refl n) nonneg pos len seed f mem).2.1
    exact frame_call rep full hn pos len seed mem (fraction_value f.variance) (input_bound C width)

private theorem sum_bound (count : Frame n → ℕ) (fs : List (Frame n)) (B : ℕ)
    (fit : ∀ f ∈ fs, count f ≤ B) :
    (fs.map count).sum ≤ fs.length * B := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun f h => fit f (List.mem_cons_of_mem _ h)) (fit x List.mem_cons_self)

/-- Sum of the exact logical instruction counts for canonical calls.
This accounts for all the searches and gcd iterations and excludes
any instructions that a future driver may use between calls. -/
theorem plan_fuel (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (pos : 0 < initial) (val : (p.num : ℚ) / p.den = initial) :
    let C := cache D X y
    let sq := gsLengthSq A
    let F := inputBits C p
    let count := fun f : Frame n => fuel C f.start (pack f.variance) (f.data sq) f.variance
    ((plan sq initial n).map count).sum ≤ (n+1) * stepBudget n (3*F + n*Spine.growth n) := by
  intro C sq F count
  obtain ⟨_, length, _, eq, _, calls⟩ := plan_interface rep full hn pos val
  apply le_trans (sum_bound count _ _ ?_) (Nat.mul_le_mul_right _ length)
  intro f mem
  have bound := (calls f mem).duration
  rw [eq] at bound
  exact bound

/-- Reservation for a possibly signed, unreduced first pair followed by
canonical calls. There is exactly one three-instruction header update per
edge. Only the subroutine work is counted, with no proposed driver control. -/
theorem plan_with_reloads (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (pos : 0 < initial) (val : (p.num : ℚ) / p.den = initial) :
    let C := cache D X y
    let sq := gsLengthSq A
    let F := inputBits C p
    let rest := (plan sq initial n).tail
    let first := fuel C 0 p (Pick.suffixData sq 0) initial
    let count := fun f : Frame n => 3 + fuel C f.start (pack f.variance) (f.data sq) f.variance
    first + (rest.map count).sum ≤ (n+1) * stepBudget n (3*F + n*Spine.growth n) + 3*n := by
  intro C sq F rest first count
  obtain ⟨_, length, _, eq, start, calls⟩ := plan_interface rep full hn pos val
  let B := stepBudget n (3*F + n*Spine.growth n)
  have initialCost := start.duration
  rw [eq] at initialCost
  have firstLe : first ≤ B := initialCost
  have size : rest.length ≤ n := by
    unfold rest sq
    rw [List.length_tail]
    omega
  have tailLe : (rest.map count).sum ≤ n * (3+B) := by
    apply le_trans (sum_bound count rest _ ?_) (Nat.mul_le_mul_right _ size)
    intro f hf
    have sub (fs : List (Frame n)) : fs.tail ⊆ fs := by
      cases fs with
      | nil => exact fun _ h => h
      | cons x xs => exact fun _ h => List.mem_cons_of_mem x h
    have bound := (calls f (sub (plan sq initial n) hf)).duration
    rw [eq] at bound
    exact Nat.add_le_add_left bound 3
  refine (Nat.add_le_add firstLe tailLe).trans ?_
  change B + n*(3+B) ≤ (n+1)*B + 3*n
  rw [Nat.mul_add, Nat.succ_mul, Nat.mul_comm n 3]
  omega

#print axioms shared
#print axioms shared_room
#print axioms shared_fee
#print axioms frame_call
#print axioms plan_interface
#print axioms plan_fuel
#print axioms plan_with_reloads

end CVPRelease.NextNorm
