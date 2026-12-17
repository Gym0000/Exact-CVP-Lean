import ExactCVP.ReleaseRectSetupRaw

/-! # Setup cost and return certificate for an arbitrary host -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open GroupSlice (magnitudeBits magnitudeBits_eq)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

/-- Only the lengths of the binary input counts and addresses occur
in this bound, even for empty-stride tables. -/
def addrWidth (p : Bank) (n a b c d pc : ℕ) :=
  magnitudeBits p.free + magnitudeBits n + magnitudeBits a + magnitudeBits b +
    magnitudeBits c + magnitudeBits d + magnitudeBits pc + 7

def unitBound (n A : ℕ) := 1 + 3*A + Nat.pow (n+A+3) 2

def polynomial (n A : ℕ) := unitBound n A * (33 + 6*n)

def fee (p : Bank) (n a b c d pc : ℕ) :=
  polynomial n (addrWidth p n a b c d pc)

def budget (p : Bank) (n a b c d pc : ℕ) : Adaptive.Charge :=
  ⟨ticks n, fee p n a b c d pc⟩

theorem addrWidth_eq (p : Bank) (n a b c d pc : ℕ) :
    addrWidth p n a b c d pc =
      p.free.size + n.size + a.size + b.size + c.size + d.size + pc.size + 7 := by
  simp only [addrWidth, magnitudeBits_eq]

theorem cost_bound (p : Bank) (n a b c d pc : ℕ) :
    let V := window p n a b c d
    let A := addrWidth p n a b c d pc
    (V.env (pc+38)).width ≤ n+A+2 ∧ V.unit (pc+38) ≤ unitBound n A := by
  have bound : addressBits (max (ceiling p n a b c d) (pc+38)) ≤ addrWidth p n a b c d pc := by
    have pad := WalkFinish.sum_size p.free n
    have endSize : (pc+38).size ≤ max pc.size 6 + 1 := WalkFinish.sum_size pc 38
    change (max (ceiling p n a b c d) (pc+38)).size ≤ _
    simp only [ceiling, Incumbent.max_size, addrWidth_eq]
    omega
  simp only [window, Window.env, Window.unit, LinftySVP.Layered.price, unitBound]
  exact ⟨by omega, Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)⟩

theorem fee_bound (p : Bank) (n a b c d pc : ℕ) :
    ticks n ≤ fee p n a b c d pc ∧
    (window p n a b c d).unit (pc+38) * ticks n ≤ fee p n a b c d pc := by
  have le : ticks n ≤ 33 + 6*n := by rw [tick_count]; omega
  unfold fee polynomial
  exact ⟨le.trans (Nat.le_mul_of_pos_left _ (by unfold unitBound; omega)),
    Nat.mul_le_mul (cost_bound ..).2 le⟩

/-- All conclusions refer to one run, including the state from which the
subsequent search can execute. -/
structure Return (H : Program) (p : Bank) (C : Twice.Cleared d n)
    (D : RecoverRows.Arrays n a b q) (R : Twice.Tables n a b c) (h : Spec.Coeff n)
    (s t : State) : Prop where
  physical : Incumbent.Return (window p n a b c d) (s.pc+38) H s t 38 (ticks n) writes
  path : ExactRun (window p n a b c d) text s.mem t.mem (ticks n) writes
  paid : Adaptive.Move H writes (budget p n a b c d s.pc) s t ⟨ticks n, t.time-s.time⟩
  published : Published p n a b c d t.mem
  input : Raw p C D R h s.mem
  ready : Start p C D R h t

theorem placed (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (code s.pc)) :
    ∃ t, Return H p C D R h s t := by
  obtain ⟨z, path, pub⟩ := exact_run r.space r.space.room r.ports
  obtain ⟨t, ret, eq⟩ := Incumbent.place (L := s.pc+38) path live here le_rfl
  subst z
  have time := ret.span.time.trans (Nat.add_le_add_left (fee_bound ..).2 _)
  have mv := ret.move (cap := budget p n a b c d s.pc) le_rfl time
  exact ⟨t, ret, path, mv, pub, r, start (r.keep path.frame) pub ret.live (mv.well well)⟩

theorem Return.run_eq (e : Return H p C D R h s t) :
    run H (ticks n) s = PMF.pure t := e.physical.span.run

theorem Return.time (e : Return H p C D R h s t) :
    t.time ≤ s.time + fee p n a b c d s.pc :=
  Nat.sub_le_iff_le_add'.mp e.paid.bound.2

theorem Return.bound (e : Return H p C D R h s t) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds H s (ticks n) (ceiling p n a b c d)
      (n + addrWidth p n a b c d s.pc + 2) :=
  e.physical.span.prefix.mono le_rfl (cost_bound ..).1

theorem Return.runs (e : Return H p C D R h s t) :
    Runs (window p n a b c d) text s.mem (ticks n) writes
      (fun u => u = t.mem ∧ Published p n a b c d u ∧ Raw p C D R h u) :=
  e.path.runs ⟨rfl, e.published, e.input.keep e.path.frame⟩

/-- Every intermediate memory still has the raw port values, all payloads,
and a clean tail even from the original answer address. -/
theorem Return.inputs (e : Return H p C D R h s t) :
    ∀ j ≤ ticks n, ∀ u ∈ (run H j s).support, Raw p C D R h u.mem ∧
      SameOutside writes s.mem u.mem ∧ ∀ i ≥ 265, u.mem i = s.mem i := by
  intro j hj u hu
  have fr := e.physical.frame j hj u hu
  exact ⟨e.input.keep fr, fr, fun i _ => fr i (by rw [mem_writes]; omega)⟩

theorem handoff (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ t, Return H p C D R h s t ∧ Guest.Placed H t.pc (RecoverRows.program t.pc Z) := by
  unfold program at here
  obtain ⟨t, e⟩ := placed r live well (Compile.placed_left here)
  have next := Compile.placed_right here
  rw [length] at next
  exact ⟨t, e, by rw [e.physical.pc]; exact next⟩

#print axioms budget
#print axioms polynomial
#print axioms fee_bound
#print axioms placed
#print axioms Return.runs
#print axioms Return.inputs
#print axioms Return.bound
#print axioms handoff

end CVPRelease.RectSetup
