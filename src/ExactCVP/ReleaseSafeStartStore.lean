import ExactCVP.ReleaseSafeStartClock

/-!
# Observing the physical store of every integer

A sparse zero word need not occur in the support of memory. The observation
here is the execution of the store instruction itself, including for zero,
and the two states on either side of it.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open LinftySVP.Algorithm (deterministicState step_deterministic run_one instructionCost)

variable {m n k L i : ℕ} {P : Program} {s u v z : State} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule} {yes no : Text} {zs : List ℤ} {w : Window}

/-- Physical clock immediately before the store of field i. -/
def storeTick (L N i : ℕ) := loaderTicks L N + moveTicks i + 1

structure Store (P : Program) (u v : State) (p : ℕ) (value : ℤ) : Prop where
  before : u.halted = false
  fetch : P[u.pc]? = some (.store 14 15)
  pointer : u.mem 14 = ↑p
  word : u.mem 15 = value
  actual : writeTarget u.mem (.store 14 15) = some p
  law : run P 1 u = PMF.pure v
  after : v.halted = false
  pc : v.pc = u.pc + 1
  memory : v.mem = u.mem.update p value
  time : v.time = u.time + instructionCost u.mem (.store 14 15)

theorem Store.frame {p : ℕ} {value : ℤ} (h : Store P u v p value) :
    SameOutside {p} u.mem v.mem := by
  intro q hq
  rw [h.memory, Finsupp.update_apply, ite_eq_right (by simpa using hq)]

theorem Store.read {p : ℕ} {value : ℤ} (h : Store P u v p value) : v.mem p = value := by
  rw [h.memory]
  simp

/-- A single iteration starts with two physical operations on the original
memory. The old destination and all contents of register 15 are irrelevant. -/
theorem store_placed (cur : Cursor L zs i s.mem) (next : i < zs.length)
    (live : s.halted = false) (place : At P s.pc (loopCode s.pc)) :
    ∃ u v, run P 1 s = PMF.pure u ∧ u.pc = s.pc+1 ∧
      u.mem = s.mem.update 15 (s.mem (30+i)) ∧
      Store P u v (a L+i) zs[i] := by
  let x := deterministicState s (.load 15 12)
  let y := deterministicState x (.store 14 15)
  have load : P[s.pc]? = some (.load 15 12) := place 0 (by change 0 < 6; decide)
  have read : x.mem = s.mem.update 15 (s.mem (30+i)) := by
    change s.mem.update 15 (s.mem (s.mem 12).toNat) = _
    rw [cur.read, Int.toNat_natCast]
  have ptr : x.mem 14 = ↑(a L+i) := by rw [read]; simp [Finsupp.update_apply, cur.dest]
  have val : x.mem 15 = zs[i] := by rw [read]; simp [wordsAt_get cur.src i next]
  have store : P[x.pc]? = some (.store 14 15) := place 1 (by change 1 < 6; decide)
  refine ⟨x, y, (run_one _ _).trans (step_deterministic _ _ _ live load (by simp) (by simp)),
    rfl, read, rfl, store, ptr, val, ?_, (run_one _ _).trans
      (step_deterministic _ _ _ rfl store (by simp) (by simp)), rfl, rfl, ?_, rfl⟩
  · simp only [writeTarget, ptr, Int.toNat_natCast]
  · change x.mem.update (x.mem 14).toNat (x.mem 15) = _
    rw [ptr, Int.toNat_natCast, val]

/-- At every field, the placement-independent block certificate and the
actual host reads and writes all refer to the very same input memory. -/
theorem Public.store_at (h : Public P z c B t yes no k) (r : Fin (Input.fields B t).length) :
    let xs := cvpBits B t
    let N := (Input.fields B t).length
    let d := storeTick xs.length (Input.fieldCount m n) r.val
    ∃ s u v, execute P xs (d-1) = PMF.pure s ∧ s.pc = 93 ∧
      Cursor xs.length (Input.fields B t) r.val s.mem ∧
      Runs (inputWindow c B t) copyText s.mem 5 (moveWrites xs.length N)
        (Cursor xs.length (Input.fields B t) (r.val+1)) ∧
      PrefixIn copyText s.mem 5 (moveWrites xs.length N) ∧
      execute P xs d = PMF.pure u ∧ u.pc = 94 ∧
      Store P u v (a xs.length+r.val) ((Input.fields B t).get r) ∧
      execute P xs (d+1) = PMF.pure v ∧ v.pc = 95 ∧ d+1 ≤ k := by
  intro xs N d
  obtain ⟨_, s, _, before, live, pc, cursor, _⟩ := h.breakpoint r.isLt.le
  rw [ite_eq_left r.isLt] at pc
  have here : At P s.pc (loopCode s.pc) := by
    rw [pc]
    have after := h.place.right
    rw [Input.code_length] at after
    exact after.left.right
  obtain ⟨u, v, read, more, _, step⟩ := store_placed cursor r.isLt live here
  obtain ⟨trace, next⟩ := copy_trace (fits_input c B t) cursor r.isLt
  have law : run P d (init (loadBits xs)) = PMF.pure u :=
    (Input.continue_run before 1).trans read
  refine ⟨s, u, v, before, pc, cursor,
    ⟨_, 5, trace.steps, le_rfl, next, trace.frame, trace.writes⟩, trace.writes,
    law, by rw [more, pc], step, (Input.continue_run law 1).trans step.law,
    by rw [step.pc, more, pc], ?_⟩
  have bound : r.val < Input.fieldCount m n := by rw [← Input.fields_length B t]; exact r.isLt
  rw [h.exact_ticks]
  unfold d storeTick xs entryTicks tailTicks moveTicks
  omega

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.storeTick
#print axioms CVPRelease.SafeStart.store_placed
#print axioms CVPRelease.SafeStart.Public.store_at
