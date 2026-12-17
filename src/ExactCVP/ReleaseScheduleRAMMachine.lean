import ExactCVP.ReleaseScheduleRAMState

/-! # Closed execution of a straight-line control fragment

All prices below use the operands of the successive physical memories.
There are no jumps. Even the charged upper bound is independent of the PC.
-/
namespace CVPRelease.ScheduleRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def window (B : ℕ) : Window := ⟨258,258,B,by decide⟩

theorem operand_width (B : ℕ) : ((window B).env 0).width = B + 11 := by
  change B + addressBits (max 258 0) + 2 = _
  rw [show addressBits (max 258 0) = 9 by decide]

/-- Exact fuel and a quadratic upper bound for a register-only fragment. -/
def budget (n B : ℕ) : Adaptive.Charge := ⟨n,(28 + Nat.pow (B+12) 2)*n⟩

theorem unit_eq (B : ℕ) : (window B).unit 0 = 28 + (B+12)^2 := by
  rw [Window.unit, operand_width, price,
    show addressBits (max (window B).hi 0) = 9 from (by decide : addressBits (max 258 0) = 9)]

theorem budget_mono {B D n : ℕ} (h : B ≤ D) : (budget n B).fits (budget n D) :=
  ⟨le_rfl, Nat.mul_le_mul_right n (Nat.add_le_add_left
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 12) 2) 28)⟩

variable {m u v : Memory} {B n : ℕ} {os xs : Ops} {E F : Finset ℕ}
  {H : Program} {s t : State}

/-- A compositional certificate before choosing the enclosing program. -/
structure Checked (B : ℕ) (os : Ops) (m u : Memory) (E : Finset ℕ) : Prop where
  safe : safeBlock (window B) os m
  targets : writesIn E os m
  out : evalBlock os m = u

namespace Checked

theorem frame (r : Checked B os m u E) : SameOutside E m u :=
  r.out ▸ evalBlock_frame r.targets

theorem enlarge (r : Checked B os m u E) (sub : E ⊆ F) : Checked B os m u F := by
  refine ⟨r.safe,?_,r.out⟩
  have h := r.targets
  clear r
  induction os generalizing m with
  | nil => trivial
  | cons op os ih => exact ⟨sub h.1, ih h.2⟩

theorem append (r : Checked B os m u E) (q : Checked B xs u v E) :
    Checked B (os ++ xs) m v E := by
  induction os generalizing m with
  | nil =>
    have eq : m = u := r.out
    subst m
    exact q
  | cons op os ih =>
    have next := ih (m := (op.lower bank 0).eval m false) ⟨r.safe.2.2,r.targets.2,r.out⟩
    exact ⟨⟨r.safe.1,r.safe.2.1,next.safe⟩,⟨r.targets.1,next.targets⟩,next.out⟩

theorem exactRun (r : Checked B os m u E) (len : os.length = n) :
    Edge.ExactRun (window B) (block os) m u n E := by
  rw [← len, ← r.out]
  exact Edge.ExactRun.ofBlock os r.safe r.targets

theorem runs (r : Checked B os m u E) (len : os.length = n)
    {post : Memory → Prop} (out : post u) :
    Runs (window B) (block os) m n E post := (r.exactRun len).runs out

theorem price_le (r : Checked B os m u E) (len : os.length = n) :
    Clear.blockCharge os m ≤ (budget n B).time := by
  have pay := WalkAdvance.charge_bound r.safe
  rw [unit_eq,len] at pay
  exact pay

end Checked

/-- A single common witness for the deterministic run, exact clock sum,
operand bound, physical write prefix, return address, and library semantics. -/
structure Return (H : Program) (os : Ops) (B n : ℕ) (E : Finset ℕ) (s t : State) : Prop where
  checked : Checked B os s.mem t.mem E
  len : os.length = n
  site : Guest.Placed H s.pc (code (block os) s.pc)
  start : s.halted = false
  first : H[s.pc]? = some (.const 20 0)
  next : t.pc = s.pc + n
  move : Adaptive.Move H E (budget n B) s t ⟨n,Clear.blockCharge os s.mem⟩
  bounds : PrefixBounds H s n 258 (B+11)

theorem Checked.placed (r : Checked B os s.mem u E) (len : os.length = n)
    (size : (lowered (block os)).size = n) (pos : 0 < n)
    (zero : (code (block os) s.pc)[0]? = some (.const 20 0))
    (live : s.halted = false) (here : Guest.Placed H s.pc (code (block os) s.pc)) :
    ∃ t, Return H os B n E s t ∧ t.mem = u := by
  have loc : At H s.pc (fragment ctl (lowered (block os)) s.pc) := here
  obtain ⟨t,mem,pc,running,spans⟩ := Steps.block os r.safe s rfl
  have path := (spans H live loc _ le_rfl).run
  have clock := Clear.block_time r.safe live loc path
  have bounds := WalkAdvance.block_prefix r.safe live loc
  have pre := prefixIn_block os r.safe r.targets
  have fetch := here 0 (by rw [code_length,size]; exact pos)
  have mt := mem.trans r.out
  rw [size] at pc
  rw [len] at pre path bounds
  rw [operand_width] at bounds
  exact ⟨t, ⟨mt.symm ▸ r,len,here,live,fetch.trans zero,pc,
    ⟨⟨path,running live,clock,pre H s rfl live loc⟩,le_rfl,r.price_le len⟩,bounds⟩, mt⟩

namespace Return

variable (r : Return H os B n E s t)
include r

theorem run_eq : run H n s = PMF.pure t := r.move.path.run_eq

theorem live : t.halted = false := r.move.path.live

theorem frame : SameOutside E s.mem t.mem := r.move.frame

theorem written : PrefixIn (block os) s.mem n E := (r.checked.exactRun r.len).writes

theorem prefix_writes : WritePrefix H s n E := r.move.path.writes

theorem prefix_frame {j : ℕ} (hj : j ≤ n) {z : State} (hz : z ∈ (run H j s).support) :
    SameOutside E s.mem z.mem := r.prefix_writes.frame j hj z hz

theorem library : Runs (window B) (block os) s.mem n E (fun u => u = t.mem) :=
  r.checked.runs r.len rfl

theorem clock : t.time = s.time + Clear.blockCharge os s.mem := r.move.path.time

theorem paid : t.time ≤ s.time + (28 + (B+12)^2)*n :=
  r.clock.le.trans (Nat.add_le_add_left r.move.bound.2 _)

theorem elapsed : Adaptive.Move H E (budget n B) s t ⟨n,t.time - s.time⟩ := by
  rw [r.clock,Nat.add_sub_cancel_left]
  exact r.move

theorem resume (k : ℕ) : run H (n+k) s = run H k t := by
  rw [run_add,r.run_eq,PMF.pure_bind]

/-- The initial zero write suffices even when the incoming peak is stale. -/
theorem prefix_peak {j : ℕ} (hj : 0 < j) {z : State} (hz : z ∈ (run H j s).support) :
    WellFormed z ∧ z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [Nat.add_comm j 1,run_add,run_one,step_const H s 20 0 r.start r.first,
      PMF.pure_bind] at hz
    have well : WellFormed (constState s 20 0) := advance_wellFormed ..
    have peak : (constState s 20 0).peak ≤ max s.peak (space s.mem) := by
      change max s.peak (space (s.mem.update 20 0)) ≤ _
      rw [update_zero_eq_erase]
      exact max_le_max le_rfl (space_erase_le ..)
    have time : s.time ≤ (constState s 20 0).time := Nat.le_add_right ..
    exact ⟨Verdict.run_wellFormed H j well hz,
      (peak_le_initial_plus_twice_elapsed H j _ z well hz).trans
        (Nat.add_le_add peak (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left time _)))⟩

theorem well_peak (pos : 0 < n) :
    WellFormed t ∧ t.peak ≤ max s.peak (space s.mem) + 2*(budget n B).time := by
  have seen : t ∈ (run H n s).support := by rw [r.run_eq,PMF.mem_support_pure_iff]
  have e := r.prefix_peak pos seen
  exact ⟨e.1, e.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 r.elapsed.bound.2) _)⟩

end Return

theorem fixed (p q : ℕ) :
    code prologue p = code prologue q ∧ code header p = code header q ∧
    code epilogue p = code epilogue q :=
  ⟨WalkAdvance.block_fixed prologueOps p q,WalkAdvance.block_fixed headerOps p q,
    WalkAdvance.block_fixed epilogueOps p q⟩

#print axioms window
#print axioms budget
#print axioms Checked.placed
#print axioms Return.paid
#print axioms Return.well_peak
#print axioms fixed

end CVPRelease.ScheduleRAM
