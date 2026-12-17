import ExactCVP.ReleaseRouteKeysRAMRun

/-!
# Charged time and polynomial envelopes

A list of actual instruction charges distinguishes the exact instruction
clock from the operand-dependent time. Each entry uses the instruction
fetched at that PC, with the memory immediately before its execution.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

open LinftySVP.Algorithm renaming State → CPU, Program → Image, Instr → Opcode,
  run → execute, step → machineStep, instructionCost → tariff
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {P : Image} {s z : CPU} {k : ℕ} {a : Table} {W : Window}

/-- Physical charges along successive machine steps. -/
inductive Charges (P : Image) : CPU → CPU → List ℕ → Prop where
  | done (s : CPU) : Charges P s s []
  | next {s t z : CPU} {op : Opcode} {xs : List ℕ}
      (live : s.halted = false) (fetch : P[s.pc]? = some op)
      (step : t ∈ (machineStep P s).support) (tail : Charges P t z xs) :
      Charges P s z (tariff s.mem op :: xs)

private theorem step_cost {t : CPU} (live : t.halted = false)
    (h : t ∈ (machineStep P s).support) :
    s.halted = false ∧ ∃ op, P[s.pc]? = some op ∧ t.time = s.time + tariff s.mem op := by
  have running : s.halted = false := by
    by_contra! off
    replace off := Bool.eq_true_of_not_eq_false off
    rw [LinftySVP.Algorithm.step_halted P s off] at h
    have eq := (PMF.mem_support_pure_iff _ _).mp h
    simp [eq,off] at live
  refine ⟨running,?_⟩
  unfold machineStep FasterSVP.RAM.step at h
  rw [ite_eq_right (by simp [running])] at h
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    contradiction
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    contradiction
  · rename_i d fetch
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨_,fetch,rfl⟩
  · rename_i op _ _ fetch
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact ⟨_,fetch,rfl⟩

/-- Exact time identity on a live return, with one charge per instruction. -/
def Paid (P : Image) (s z : CPU) (k : ℕ) :=
  ∃ xs, Charges P s z xs ∧ xs.length = k ∧ z.time = s.time + xs.sum

theorem paid_of_support (h : z ∈ (execute P k s).support) (live : z.halted = false) :
    Paid P s z k := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    exact ⟨[],.done _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨t,step,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have running : t.halted = false := by
      by_contra! off
      replace off := Bool.eq_true_of_not_eq_false off
      rw [FasterSVP.RAM.run_halted P k t off] at tail
      have eq := (PMF.mem_support_pure_iff _ _).mp tail
      simp [eq,off] at live
    obtain ⟨on,op,fetch,time⟩ := step_cost running step
    obtain ⟨xs,chain,len,total⟩ := ih tail
    exact ⟨_,.next on fetch step chain,by simp [len],by rw [List.sum_cons,total,time,Nat.add_assoc]⟩

theorem paid_of_run (path : execute P k s = PMF.pure z) (live : z.halted = false) :
    Paid P s z k :=
  paid_of_support (by simp [path]) live

/-- An explicit polynomial majorant. Its only address argument is a bit length. -/
def payload (n j x l : ℕ) := x+n+j+((j+2)*n+l)+16
def unitBound (n j x l A : ℕ) := 1 + 3*A + Nat.pow (payload n j x l + A + 3) 2
def rowBound (n j : ℕ) := n*(12*n+28)+6*j+31 + 9*n + 6*(j+1) + 57
def levelBound (n j l : ℕ) := 32 + 6*((j+2)*n) + 7*l + (rowBound n j + 3)
def rowCharge (n j x l A : ℕ) := unitBound n j x l A * rowBound n j
def charge (u n j x l A : ℕ) := (u+1) * (unitBound n j x l A * levelBound n j l)

namespace Table

variable (a : Table)

theorem w_le : a.w ≤ a.j+1 := by unfold w RouteKey.residueBits; omega

theorem b_le : a.b ≤ (a.j+2)*a.n :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ a.w_le)

theorem row_bound : a.priceRow ≤ rowBound a.n a.j := by
  let arg : KeyRow.Request := ⟨a.d,a.m,a.j,fun _ => 0,a.M,a.src,a.mat,a.tmp⟩
  have h : Clock.keyTicks a.d a.m a.j ≤ a.n*(12*a.m+28)+6*a.j+31 := Clock.keyTicks_le arg
  have hm : a.m ≤ a.n := Nat.le_add_left ..
  have hc : a.n*(12*a.m+28) ≤ a.n*(12*a.n+28) := Nat.mul_le_mul_left _ (by omega)
  rw [a.row_formula]
  unfold rowBound
  have := a.w_le
  omega

theorem clock_bound {l : ℕ} (hl : a.pathBits ≤ l) :
    a.clock ≤ (a.u+1) * levelBound a.n a.j l := by
  have row : a.priceRow+3 ≤ levelBound a.n a.j l :=
    (Nat.add_le_add_right a.row_bound _).trans (Nat.le_add_left ..)
  have base : 32 + 6*a.b + 7*a.pathBits ≤ levelBound a.n a.j l := by
    unfold levelBound
    have := a.b_le
    omega
  rw [a.clock_formula,Nat.succ_mul a.u (levelBound a.n a.j l), Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ row) base

theorem payload_le : a.width ≤ payload a.n a.j a.coeffBits a.pathBits := by
  unfold width radixBits payload
  have := a.b_le
  omega

end Table

/-- Recheck in the required width, so even an excessively wide ambient
window does not inflate the bound on this piece of code. -/
def tight (W : Window) (a : Table) := {W with width := a.width}

theorem Layout.tighten (l : Layout a W) : Layout a (tight W a) :=
  ⟨l.srcHigh,l.matHigh,l.pathsHigh,l.tmpHigh,l.keysHigh,l.flagsHigh,
    l.srcEnd,l.matEnd,l.pathsEnd,l.tmpEnd,l.keysEnd,l.flagsEnd,l.separate,
    l.tmpKeys,l.tmpFlags,l.outputs,le_rfl⟩

theorem unit_le (W : Window) (a : Table) (L : ℕ) :
    (tight W a).unit L ≤ unitBound a.n a.j a.coeffBits a.pathBits (addrBits (max W.hi L)) := by
  unfold Window.unit Window.env price tight unitBound
  dsimp only
  apply Nat.add_le_add_left
  exact Nat.pow_le_pow_left (by have := a.payload_le; omega) _

theorem rowCharge_le (W : Window) (a : Table) (L : ℕ) :
    (tight W a).unit L * a.priceRow ≤
      rowCharge a.n a.j a.coeffBits a.pathBits (addrBits (max W.hi L)) :=
  Nat.mul_le_mul (unit_le W a L) a.row_bound

theorem charge_le (W : Window) (a : Table) (L : ℕ) :
    (tight W a).unit L * a.clock ≤
      charge a.u a.n a.j a.coeffBits a.pathBits (addrBits (max W.hi L)) := by
  rw [charge,Nat.mul_left_comm (a.u+1)]
  exact Nat.mul_le_mul (unit_le W a L) (a.clock_bound le_rfl)

#print axioms unitBound
#print axioms rowCharge
#print axioms charge

end CVPRelease.RouteKeysRAM
