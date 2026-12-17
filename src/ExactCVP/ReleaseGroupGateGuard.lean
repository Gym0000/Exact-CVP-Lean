import ExactCVP.ReleaseGroupGateCost

/-! # Measuring the fixed charge without a single indirect access -/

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

open RSA.Machine.Primitives
open BudgetGate (Word)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {w : ℕ}

def guardRegs : Finset ℕ := {26,27,250,251,252,253,254,256}

structure Saved (D : Data m n) (a : D.Draw) (s : Memory) : Prop where
  balance : s 251 = (D.Q : ℤ) - D.total a
  count : s 252 = (D.K a : ℤ)
  base : s 253 = (D.base : ℤ)
  emit : s 254 = if D.K a ≤ D.Q then 1 else 0

structure Guarded (D : Data m n) (a : D.Draw) (s : Memory) : Prop extends Saved D a s where
  bit : s 250 = if D.Pass a then 1 else 0

theorem Guarded.agreement (d : Guarded D a s) :
    decide (s 250 = 1) = Meter.admitPairs D.c n D.u D.v (D.K a) := by
  rw [d.bit,Meter.admitPairs]
  by_cases ok : D.Pass a
  · rw [ite_eq_left ok,decide_eq_true ok]; rfl
  · rw [ite_eq_right ok,decide_eq_false ok]; rfl

theorem Saved.keep (d : Saved D a s)
    (same : ∀ j, 251 ≤ j → j ≤ 254 → z j = s j) : Saved D a z := by
  constructor <;> rw [same _ (by decide) (by decide)]
  exacts [d.balance,d.count,d.base,d.emit]

theorem Guarded.keep (d : Guarded D a s)
    (same : ∀ j, 250 ≤ j → j ≤ 254 → z j = s j) : Guarded D a z :=
  ⟨d.toSaved.keep (fun j lo hi => same j (by omega) hi),
    (same _ le_rfl (by decide)).trans d.bit⟩

theorem measure_safe (l : Layout D) (e : Entry D a s) (w : ℕ) :
    safeBlock (D.window a w) measureOps s := by
  let W := D.window a w
  have hi := l.bank a w
  have total := l.total a w
  have q : Word W D.Q := Layout.word (l.majorant a).2.2.2.2.1
  have base : Word W D.base := Layout.word (l.majorant a).2.2.2.2.2
  have uv : Word W (D.u + D.v) := total.mono (Nat.le_add_right ..)
  have wu : Word W D.u := uv.mono (Nat.le_add_right ..)
  have wv : Word W D.v := uv.mono (Nat.le_add_left ..)
  have wk : Word W (D.K a) := total.mono (Nat.le_add_left ..)
  have bit : bits (s 215) ≤ (W.env 0).width := by
    rw [e.emit]
    split
    · exact address_word (i := 1) (by unfold W; omega)
    · exact Nat.zero_le _
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  change safeBlock W _ _
  change 256 < W.hi at hi
  simp [measureOps,safeBlock,safeOp,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
    operands,memoryAddresses,Finsupp.update_apply,e.resident.ports.count,
    e.resident.ports.countY,e.count,e.base,e.quota,bit,zero]
  simp only [← Nat.cast_add]
  repeat' apply And.intro
  all_goals first | exact wu | exact wv | exact wk | exact base | exact q | exact uv | exact total | omega

theorem measure_run (l : Layout D) (e : Entry D a s) (w : ℕ) :
    Runs (D.window a w) (block measureOps) s 8 guardRegs
      (fun y => Saved D a y ∧ y 27 = (D.total a : ℤ) - D.Q) := by
  apply Runs.block _ (measure_safe l e w)
  · simp [measureOps,writesIn,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.writeAddress,guardRegs]
  · refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;>
      simp [measureOps,evalBlock,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,
        e.resident.ports.count,e.resident.ports.countY,e.count,e.base,e.quota,e.emit,Data.total]

/-- Use the budget gate's actual signed nonpositive test on the excess.
The previous emission bit never substitutes for the stronger test. -/
theorem guard_run (l : Layout D) (e : Entry D a s) (w : ℕ) :
    Runs (D.window a w) guardText s 12 guardRegs (Guarded D a) := by
  apply (measure_run l e w).seq_same (j := 4)
  rintro y _ ⟨old,diff⟩
  have q : Word (D.window a w) D.Q := Layout.word (l.majorant a).2.2.2.2.1
  have bit := BudgetGate.nonpos_run r[250] (E := {250,256}) (l.bank a w)
    (by decide) (by decide) diff ((l.total a w).diff q)
  apply bit.mono (by decide) le_rfl
  intro z fr hz
  refine ⟨old.keep (fun j lo hi => fr j (by simp; omega)),?_⟩
  change z 250 = ((decide (D.Pass a)).toNat : ℤ) at hz
  rw [hz]
  by_cases ok : D.Pass a <;> simp [ok]

theorem guard_high {j : ℕ} (hi : 256 < j) : j ∉ guardRegs := by
  simp [guardRegs]
  omega

theorem Entry.after_guard (e : Entry D a s) (l : Layout D)
    (fr : SameOutside guardRegs s z) : Entry D a z := by
  refine ⟨e.resident.keep l (fun j lo hi => fr j (by simp [guardRegs]; omega))
    (fun j hi _ => fr j (guard_high hi)), (fr _ (by decide)).trans e.quota,
    (fr _ (by decide)).trans e.base,(fr _ (by decide)).trans e.count,
    (fr _ (by decide)).trans e.emit,?_⟩
  intro ok
  apply (e.ids ok).keep _ fr
  exact Finset.disjoint_left.mpr fun _ hj => guard_high
    ((l.space a).ids.high.trans_le (mem_rg.mp hj).1)

#print axioms Guarded.agreement
#print axioms Saved.keep
#print axioms Guarded.keep
#print axioms measure_safe
#print axioms measure_run
#print axioms guard_high
#print axioms guard_run
#print axioms Entry.after_guard

end CVPRelease.GroupGate
