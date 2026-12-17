import ExactCVP.ReleaseGroupGateBranch

/-! # A deterministic returning suffix with branch-dependent writes -/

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


variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {w i k : ℕ}

def writes (D : Data m n) (a : D.Draw) : Finset ℕ :=
  guardRegs ∪ (if D.Pass a then setupRegs ∪ buildWrites D a else rejectRegs)

/-- Register 255 means reject. The pass word at 250 has the opposite polarity.
An accepted state contains the complete builder output and its input tables. -/
structure Output (D : Data m n) (a : D.Draw) (z : Memory) : Prop extends Guarded D a z where
  reject : z 255 = if D.Pass a then 0 else 1
  built : D.Pass a → D.Built a z
  input : D.Pass a → D.BuildEntry a z

/-- The actual elapsed ticks decompose at the guard, setup and call.
In the other direction only the test, flag store and transfer execute. -/
structure Path (D : Data m n) (a : D.Draw) (w : ℕ) (s z : Memory) (k : ℕ) : Prop where
  bound : k ≤ D.ticks a
  exactRun : ExactRun (D.window a w) code s z k (writes D a)
  output : Output D a z
  via : ∃ g i, i ≤ 12 ∧ ExactRun (D.window a w) guardText s g i guardRegs ∧ Guarded D a g ∧
    (¬D.Pass a → k = i+4 ∧ z = (g.update 255 1).update 256 1) ∧
    (D.Pass a → ∃ y j, k = i + (1 + (15+j)) ∧
      ExactRun (D.window a w) (block setupOps) g y 15 setupRegs ∧ D.BuildEntry a y ∧
      j ≤ GroupBuild.ticks (D.e a) D.v m n ∧
      ExactRun (D.window a w) GroupBuild.buildText y z j (buildWrites D a) ∧
      D.BuildResult a y z)

theorem path (l : Layout D) (e : Entry D a s)
    (b : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift) :
    ∃ z k, Path D a w s z k := by
  obtain ⟨g,i,steps,le,d,fr,pre⟩ := guard_run l e w
  have guardPath : ExactRun (D.window a w) guardText s g i guardRegs := ⟨steps,fr,pre⟩
  by_cases ok : D.Pass a
  · obtain ⟨z,_,_,_,⟨head,flag,call⟩,_⟩ := accepted_run l (e.after_guard l fr) d ok b
    obtain ⟨y,j,setup,args,hi,build,out⟩ := call.called
    have body := (setup.enlarge (Finset.subset_union_left (s₂ := buildWrites D a))).seq
      (build.enlarge Finset.subset_union_right)
    have route := accept_exact l d ok body
    refine ⟨z,i+(1+(15+j)),?_,?_,⟨head,flag.trans (ite_eq_left ok).symm,
      fun _ => out.toBuilt, fun _ => out.input⟩,
      g,i,le,guardPath,d,fun fail => (fail ok).elim,fun _ => ⟨y,j,rfl,setup,args,hi,build,out⟩⟩
    · rw [Data.ticks,ite_eq_left ok]
      omega
    · rw [writes,ite_eq_left ok]
      exact (guardPath.enlarge Finset.subset_union_left).seq
        (route.enlarge Finset.subset_union_right)
  · have route := reject_exact l d ok w
    have head := d.keep (z := (g.update 255 1).update 256 1)
      (fun j _ hi => route.frame j (by simp [rejectRegs]; omega))
    refine ⟨_,i+4,?_,?_,⟨head,?_,fun pass => (ok pass).elim,fun pass => (ok pass).elim⟩,
      g,i,le,guardPath,d,fun _ => ⟨rfl,rfl⟩,fun pass => (ok pass).elim⟩
    · rw [Data.ticks,ite_eq_right ok]
      omega
    · rw [writes,ite_eq_right ok]
      exact (guardPath.enlarge Finset.subset_union_left).seq
        (route.enlarge Finset.subset_union_right)
    · simp [Finsupp.update_apply,ok]

theorem Path.runs (h : Path D a w s z k) :
    Runs (D.window a w) code s (D.ticks a) (writes D a)
      (fun y => y = z ∧ Output D a y) :=
  ⟨z,k,h.exactRun.steps,h.bound,⟨rfl,h.output⟩,h.exactRun.frame,h.exactRun.writes⟩

theorem suffix_run (l : Layout D) (e : Entry D a s)
    (b : GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift) :
    Runs (D.window a w) code s (D.ticks a) (writes D a) (Output D a) := by
  obtain ⟨_,_,p⟩ := path l e b
  exact p.runs.result fun _ _ h => h.2

theorem paid_run {P : Program} {t y : State} (h : Input D t.mem) (d : D.Paid P t a y i) :
    Runs (D.window a (D.width t.mem)) code y.mem (D.ticks a) (writes D a) (Output D a) :=
  suffix_run h.layout (entry_of_paid h d) h.resident.bounds

theorem Output.decision (o : Output D a z) :
    (z 255 = 0 ↔ D.Pass a) ∧ (z 255 = 1 ↔ D.Q < D.total a) ∧
    (z 250 = 1 ↔ D.Pass a) ∧ (z 254 = 1 ↔ D.K a ≤ D.Q) := by
  rw [o.reject,o.bit,o.emit]
  unfold Data.Pass
  split_ifs <;> omega

theorem Output.required (o : Output D a z) (ok : z 255 = 0) :
    z 254 = 1 ∧ z 251 = ((D.Q - D.total a : ℕ) : ℤ) ∧ D.Built a z := by
  have pass := o.decision.1.mp ok
  exact ⟨o.decision.2.2.2.mpr (D.fits a pass),o.balance.trans (Nat.cast_sub pass).symm,
    o.built pass⟩

theorem Output.agrees {P : Program} {t y : State} (o : Output D a z)
    (d : D.Paid P t a y i) :
    z 252 = y.mem 214 ∧ z 253 = y.mem 213 ∧ z 254 = y.mem 215 ∧
    decide (z 250 = 1) = BucketJoint.fitsPairs y.mem D.v ∧
    (z 255 = 0 → y.mem 215 = 1 ∧ z 248 = (BucketJoint.next y.mem : ℤ)) := by
  refine ⟨o.count.trans d.output.result.count.symm, o.base.trans d.output.result.answer.1.symm,
    o.emit.trans d.output.result.flag.symm,o.toGuarded.agreement.trans (d.pair_test D.v).symm,?_⟩
  intro h
  have ok := o.decision.1.mp h
  rw [d.output.stop]
  exact ⟨(d.output.result.accept (D.fits a ok)).1,(o.input ok).ports.free⟩

#print axioms path
#print axioms Path.runs
#print axioms Output.required
#print axioms suffix_run
#print axioms paid_run
#print axioms Output.decision
#print axioms Output.agrees

end CVPRelease.GroupGate
