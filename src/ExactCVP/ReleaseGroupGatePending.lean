import ExactCVP.ReleaseGroupGateSlice

/-! # Restoring the separate budget interface when group ports are retired

Register 210 holds m during group construction and 212 holds the matrix
base. A later caller cannot treat either as a budget result. This optional
block restores the eight words of BudgetGate.Request.Ready, leaving 206,
the group count, the saved header, and all high memory alone. It does not
read a tile count or execute the second gate.
-/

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

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open RSA.Machine.Primitives

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

def restoreOps : Ops :=
  [.const r[200] 0, .add r[201] r[124] r[200], .add r[202] r[125] r[200],
   .add r[203] r[122] r[200], .add r[204] r[123] r[200], .add r[205] r[252] r[200],
   .add r[210] r[250] r[200], .add r[212] r[251] r[200], .add r[200] r[121] r[200]]

def restoreText := block restoreOps
def restoreProgram (pc : ℕ) := fragment ctl (lowered restoreText) pc
def restoreRegs : Finset ℕ := {200,201,202,203,204,205,210,212}

def restoreWindow (D : Data m n) : Window :=
  ⟨258,257,D.wordWidth 0 + D.c.h.size + D.c.q.size,by decide⟩

/-- A stable interface to carry through later group work. Only these
low cells are inputs of the optional adapter. -/
structure Pending (D : Data m n) (a : D.Draw) (s : Memory) : Prop where
  ports : Ports D s
  guard : Guarded D a s

theorem Pending.keep (h : Pending D a s)
    (low : ∀ i, 120 ≤ i → i ≤ 131 → z i = s i)
    (header : ∀ i, 250 ≤ i → i ≤ 254 → z i = s i) : Pending D a z :=
  ⟨h.ports.keep low,h.guard.keep header⟩

theorem Extracted.pending {j : ℕ} {key : Coeff n} (e : Extracted D a j key s z)
    (h : Pending D a s) : Pending D a z :=
  h.keep (fun i lo hi => e.ports i lo (by omega)) (fun i lo hi => e.header i lo (by omega))

theorem restore_safe (l : Layout D) (h : Pending D a s) : safeBlock (restoreWindow D) restoreOps s := by
  let W := restoreWindow D
  have cover : D.scale+2 ≤ W.width := by simp only [W,restoreWindow,Data.wordWidth]; omega
  have sizes := Layout.capacity_size (D := D)
  have cap : D.capacity < 2^D.scale := Nat.size_le.mp (by omega)
  have v : D.v < 2^D.scale := Nat.size_le.mp (by omega)
  have u := (l.majorant a).1
  have k := (l.majorant a).2.1
  have q := (l.majorant a).2.2.2.2.1
  have total : BudgetGate.Word W (D.total a) := by
    apply data_word
    change (D.total a).size ≤ _
    apply le_trans _ cover
    rw [Nat.size_le,pow_add,Data.total]
    omega
  have quota : BudgetGate.Word W D.Q :=
    data_word (z := (D.Q : ℤ)) ((Nat.size_le.mpr (q.trans_lt cap)).trans (by omega))
  have rank : BudgetGate.Word W n :=
    data_word (z := (n : ℤ)) ((Nat.size_le.mpr Nat.lt_two_pow_self).trans
      (by simp only [W,restoreWindow,Data.wordWidth]; omega))
  have hs : BudgetGate.Word W D.c.h := by
    apply data_word
    change D.c.h.size ≤ _
    simp only [W,restoreWindow]; omega
  have qs : BudgetGate.Word W D.c.q := by
    apply data_word
    change D.c.q.size ≤ _
    simp only [W,restoreWindow]; omega
  have wu : BudgetGate.Word W D.u := total.mono (by unfold Data.total; omega)
  have wv : BudgetGate.Word W D.v := total.mono (by unfold Data.total; omega)
  have wk : BudgetGate.Word W (D.K a) := total.mono (Nat.le_add_left ..)
  have bit : bits (s 250) ≤ (W.env 0).width := by
    rw [h.guard.bit]
    split
    · exact address_word (i := 1) (by change 1 ≤ 257; decide)
    · exact Nat.zero_le _
  have bal : bits (s 251) ≤ (W.env 0).width := by rw [h.guard.balance]; exact quota.diff total
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  change safeBlock W _ _
  have hi : 256 < W.hi := by change 256 < 257; decide
  simp [restoreOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,
    memoryAddresses,Finsupp.update_apply,h.ports.rank,h.ports.h,h.ports.q,h.ports.count,
    h.ports.countY,h.guard.count,bit,bal,zero]
  repeat' apply And.intro
  all_goals first | exact wu | exact wv | exact wk | exact hs | exact qs | exact rank | omega

theorem restore_exact (l : Layout D) (h : Pending D a s) :
    ∃ y, ExactRun (restoreWindow D) restoreText s y 9 restoreRegs ∧ (D.request a).Ready y := by
  have wr : writesIn restoreRegs restoreOps s := by
    simp [restoreOps,writesIn,Named.Op.lower,writeAddress,restoreRegs]
  have bit : s 250 = ((D.request a).pass.toNat : ℤ) := by
    change s 250 = ((decide (D.Pass a)).toNat : ℤ)
    rw [h.guard.bit]
    by_cases ok : D.Pass a <;> simp [ok]
  have bal : s 251 = ((D.request a).cap : ℤ) - (D.request a).total := h.guard.balance
  refine ⟨_,ExactRun.ofBlock _ (restore_safe l h) wr,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [restoreOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.ports.rank,
      h.ports.h,h.ports.q,h.ports.count,h.ports.countY,h.guard.count,bit,bal,Data.request]

theorem restore_run (l : Layout D) (h : Pending D a s) :
    Runs (restoreWindow D) restoreText s 9 restoreRegs (D.request a).Ready := by
  obtain ⟨_,x,out⟩ := restore_exact l h
  exact x.runs out

variable {P : Program} {t y : State} {i : ℕ}

theorem Outcome.pending (o : Outcome D P t a y i) : Pending D a y.mem :=
  ⟨o.frame.resident.ports,o.output.toGuarded⟩

theorem restore_placed (l : Layout D) (h : Pending D a y.mem)
    (live : y.halted = false) (code : At P y.pc (restoreProgram y.pc)) :
    ∃ v, LabelMaterial.Returned (restoreWindow D) (y.pc+9) P y v 9 9 restoreRegs ∧
      (D.request a).Ready v.mem ∧ v.mem 206 = y.mem 206 ∧
      (∀ j, 256 < j → v.mem j = y.mem j) ∧ BudgetGate.AccessBelow P y 9 257 := by
  obtain ⟨z,x,r⟩ := restore_exact l h
  obtain ⟨v,pc,ok,hv,span,time,wr,fr⟩ :=
    x.placed (post := fun u => u = z) rfl P y rfl live code (y.pc+9) le_rfl
  subst z
  exact ⟨v,⟨span.run,pc,ok,span.prefix,time,wr,fr⟩,r,x.frame _ (by decide),
    fun j hi => x.frame j (by simp [restoreRegs]; omega),BudgetGate.span_access span⟩

#print axioms restoreOps
#print axioms restoreText
#print axioms restoreProgram
#print axioms Pending.keep
#print axioms Extracted.pending
#print axioms restore_safe
#print axioms restore_exact
#print axioms Outcome.pending
#print axioms restore_run
#print axioms restore_placed

end CVPRelease.GroupGate
