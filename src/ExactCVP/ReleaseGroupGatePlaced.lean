import ExactCVP.ReleaseGroupGateFrame

/-! # Placement, real time, and the bank-only rejection path -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s y z : State} {i k w : ℕ}

open RSA.Machine.Primitives (coinFree)

/-- The static check also rules out random instructions after relocation. -/
theorem deterministic_image (t : LinftySVP.Algorithm.Structured.Stmt) (c pc : ℕ)
    (h : coinFree t = true) :
    (fragment c t pc).all BucketDraw.deterministic = true := by
  induction t generalizing pc with
  | skip => rfl
  | atom op => cases op <;> first | rfl | contradiction
  | seq x y left right =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    rw [LinftySVP.Algorithm.Structured.fragment_seq,List.all_append,left _ hx,right _ hy]
    rfl
  | ifPos r x y left right =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    rw [LinftySVP.Algorithm.Structured.fragment_ifPos,List.all_append,List.all_append,
      List.all_append,left _ hx,right _ hy]
    rfl
  | whilePos r body ih =>
    rw [LinftySVP.Algorithm.Structured.fragment_whilePos,List.all_append,List.all_append,
      ih _ h]
    rfl

theorem static_check (pc : ℕ) : (program pc).all BucketDraw.deterministic = true :=
  deterministic_image _ _ _ clean

/-- The observation budget is the actual program length for addresses,
and the actual returning instruction count for all prefix claims. -/
structure Execution (D : Data m n) (a : D.Draw) (w : ℕ) (P : Program)
    (y z : State) (k : ℕ) : Prop extends
    LabelMaterial.Returned (D.window a w) P.length P y z 447 k (GroupGate.writes D a) where
  start : y.halted = false
  placed : At P y.pc (program y.pc)
  path : Path D a w y.mem z.mem k
  silent : BucketDraw.Silent P y k
  access : BudgetGate.AccessBelow P y k (D.window a w).hi
  paid : z.time ≤ y.time + D.charge w P.length
  kept : ∀ j ≤ k, ∀ r ∈ (run P j y).support, Preserved D a y.mem r.mem

theorem placed (l : Layout D) (e : Entry D a y.mem)
    (b : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift) (live : y.halted = false)
    (place : At P y.pc (program y.pc)) : ∃ z k, Execution D a w P y z k := by
  obtain ⟨out,k,h⟩ := path l e b
  have ex : BucketDraw.Exact (D.window a w) code y.mem k (writes D a) (· = out) :=
    ⟨out,h.exactRun.steps,rfl,h.exactRun.frame,h.exactRun.writes⟩
  have pos : 0 < (lowered code).size := by rw [code_size]; decide
  obtain ⟨z,leg,eq⟩ := ex.placed pos live place
  subst out
  exact ⟨z,k,⟨leg.span.run,leg.pc,leg.live,leg.span.prefix,leg.span.time,leg.writes,
    fun j hj r hr => leg.writes.frame j hj r hr⟩,live,place,h,
    ex.silent pos (static_check _) live place,BudgetGate.span_access leg.span,
    leg.span.time.trans (Nat.add_le_add_left (l.time_le h.bound) _),
    fun j hj r hr => preserve l (leg.writes.frame j hj r hr)⟩

namespace Execution

variable (x : Execution D a w P y z k)
include x

theorem runs : Runs (D.window a w) code y.mem (D.ticks a) (GroupGate.writes D a)
    (fun r => r = z.mem ∧ Output D a r) := x.path.runs

theorem prefixIn : PrefixIn code y.mem k (GroupGate.writes D a) := x.path.exactRun.writes

theorem output : Output D a z.mem := x.path.output

theorem bound : k ≤ D.fuel := x.path.bound.trans (D.ticks_le a)

/-- The bound includes effective addresses of every instruction on the
path, independently of the values at or beyond the ID base. -/
theorem rejected (fail : ¬D.Pass a) :
    k ≤ 16 ∧ z.mem 255 = 1 ∧ z.mem 251 < 0 ∧ BudgetGate.AccessBelow P y k 257 ∧
    (∀ j, 256 < j → AtSteps P k y (fun mem op => j ∉ memoryAddresses mem op)) ∧
    (∀ l ≤ k, ∀ r ∈ (run P l y).support, ∀ j, 256 < j → r.mem j = y.mem j) ∧
    z.mem 213 = y.mem 213 ∧ z.mem 214 = y.mem 214 ∧ z.mem 215 = y.mem 215 := by
  have access := x.access
  rw [Data.window,ite_eq_right fail] at access
  have same (j : ℕ) (lo : 213 ≤ j) (hi : j ≤ 215) :=
    x.path.exactRun.frame j (fun hit => (write_cases hit).elim (fun _ => by omega)
      (fun h => fail h.1))
  refine ⟨?_,x.output.reject.trans (ite_eq_right fail),?_,access,
    fun j hi => access.excludes hi,fun l hl r hr => (x.kept l hl r hr).failed fail,
    same _ le_rfl (by decide),same _ (by decide) (by decide),same _ (by decide) le_rfl⟩
  · have h := x.path.bound
    rwa [Data.ticks,ite_eq_right fail] at h
  · rw [x.output.balance]
    unfold Data.Pass at fail
    omega

theorem reject_word (bad : z.mem 255 = 1) :
    k ≤ 16 ∧ BudgetGate.AccessBelow P y k 257 ∧
      ∀ j, 256 < j → z.mem j = y.mem j := by
  have h := x.rejected (not_le.mpr (x.output.decision.2.1.mp bad))
  exact ⟨h.1,h.2.2.2.1,h.2.2.2.2.2.1 k le_rfl z (by rw [x.result]; simp)⟩

end Execution

/-- The suffix starts at precisely the worker's exit state, without
reinitializing memory, time, or the space counter. -/
theorem after_paid (h : Input D s.mem) (d : D.Paid P s a y i)
    (place : At P y.pc (program y.pc)) :
    ∃ z k, Execution D a (D.width s.mem) P y z k ∧
      ∀ j ≤ k, ∀ r ∈ (run P j y).support, Frame D a s.mem r.mem := by
  obtain ⟨z,k,x⟩ := placed h.layout (entry_of_paid h d) h.resident.bounds d.live place
  exact ⟨z,k,x,fun j hj r hr => frame h d (x.kept j hj r hr)⟩

#print axioms deterministic_image
#print axioms static_check
#print axioms Execution.bound
#print axioms Execution.output
#print axioms Execution.prefixIn
#print axioms Execution.reject_word
#print axioms placed
#print axioms Execution.runs
#print axioms Execution.rejected
#print axioms after_paid

end CVPRelease.GroupGate
