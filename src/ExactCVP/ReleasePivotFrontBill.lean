import ExactCVP.ReleasePivotFrontCost

/-! # Determinism and the sum of actual instruction costs -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm (deterministicState instructionCost)
open LinftySVP.Algorithm renaming Instr → RamInstr

/-- A returning deterministic instruction. -/
private def ordinary : RamInstr → Bool
  | .halt | .randBit _ => false
  | _ => true

private theorem ordinary_image (c : LinftySVP.Algorithm.Structured.Stmt) (pc : ℕ) :
    (LinftySVP.Algorithm.Structured.fragment ctl c pc).all ordinary =
      RSA.Machine.Primitives.coinFree c := by
  unfold LinftySVP.Algorithm.Structured.fragment
  induction c generalizing pc with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb => simp [LinftySVP.Algorithm.Structured.locations,ha,hb,RSA.Machine.Primitives.coinFree]
  | ifPos _ a b ha hb =>
    simp only [LinftySVP.Algorithm.Structured.locations,List.map_append,List.all_append,
      List.map_cons,List.map_nil,List.all_cons,List.all_nil,ha,hb,RSA.Machine.Primitives.coinFree]
    simp [ordinary,LinftySVP.Algorithm.Structured.Event.instruction,
      LinftySVP.Algorithm.Structured.Op.instruction,Bool.and_comm]
  | whilePos _ b hb =>
    simp only [LinftySVP.Algorithm.Structured.locations,List.map_append,List.all_append,
      List.map_cons,List.map_nil,List.all_cons,List.all_nil,hb,RSA.Machine.Primitives.coinFree]
    simp [ordinary,LinftySVP.Algorithm.Structured.Event.instruction,
      LinftySVP.Algorithm.Structured.Op.instruction]

theorem ordinary_program {pc : ℕ} {op : RamInstr} (hit : op ∈ program pc) :
    op ≠ .halt ∧ ∀ a, op ≠ .randBit a := by
  have clean := List.all_eq_true.mp ((ordinary_image (lowered text) pc).trans coinFree) op hit
  cases op <;> simp_all [ordinary]

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {P : Prog} {s x y u : RamState} {k j : ℕ} {h : Entry F src w i z s.mem}

namespace Placed

variable (run : Placed (s := s) h P x y u k j) {d : ℕ} {v : RamState}
include run

/-- Neither random instructions in the host nor either surrounding
continuation can be fetched before the live return. -/
theorem fetch (early : d < 7+(k+j)) (mem : v ∈ (ramRun P d s).support) :
    ∃ op : RamInstr, P[v.pc]? = some op ∧ op ∈ program s.pc ∧
      ramRun P 1 v = PMF.pure (deterministicState v op) := by
  have live := (run.during early.le mem).1
  have lt := Link.before run.whole.actual run.whole.placed.live early mem live
  have found := List.getElem?_eq_getElem lt
  have inside := Decode.fetched run.path.steps run.start run.here early mem found
  obtain ⟨ok,clean⟩ := ordinary_program inside
  exact ⟨_,found,inside,(LinftySVP.Algorithm.run_one P v).trans
    (LinftySVP.Algorithm.step_deterministic P v _ live found ok clean)⟩

theorem pure_at (le : d ≤ 7+(k+j)) : ∃ v, ramRun P d s = PMF.pure v := by
  induction d with
  | zero => exact ⟨s,rfl⟩
  | succ d ih =>
    obtain ⟨v,law⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨op,_,_,step⟩ := run.fetch (d := d) (v := v) le (by rw [law]; simp)
    exact ⟨_,by rw [LinftySVP.Algorithm.run_add,law,PMF.pure_bind]; exact step⟩

/-- Every prefix of the same placed execution has its exact clock.
The terms in the bill use the fetched opcode and the memory just before it. -/
theorem bill : DenomRAM.Billed P s u (7+(k+j)) := by
  let N := 7+(k+j)
  have path (a : ℕ) : ∃ v, a ≤ N → ramRun P a s = PMF.pure v := by
    by_cases le : a ≤ N
    · obtain ⟨v,law⟩ := run.pure_at le
      exact ⟨v,fun _ => law⟩
    · exact ⟨s,fun bad => (le bad).elim⟩
  choose v hv using path
  have mem (a : ℕ) (le : a ≤ N) : v a ∈ (ramRun P a s).support := by rw [hv a le]; simp
  have start : v 0 = s := (PMF.mem_support_pure_iff ..).mp (mem 0 (Nat.zero_le _))
  have last : v N = u := by
    have ht := mem N le_rfl
    rw [run.whole.actual,PMF.mem_support_pure_iff] at ht
    exact ht
  let code := fun a => P[(v a).pc]?.getD (.halt : RamInstr)
  have one (a : ℕ) (lt : a < N) :
      P[(v a).pc]? = some (code a) ∧ ramRun P 1 (v a) = PMF.pure (v (a+1)) ∧
      (v (a+1)).time = (v a).time + instructionCost (v a).mem (code a) := by
    obtain ⟨op,found,_,step⟩ := run.fetch lt (mem a lt.le)
    have eq : code a = op := by simp [code,found]
    have law := hv (a+1) lt
    rw [LinftySVP.Algorithm.run_add,hv a lt.le,PMF.pure_bind] at law
    have next := mem (a+1) lt
    rw [LinftySVP.Algorithm.run_add,hv a lt.le,PMF.pure_bind,step,PMF.mem_support_pure_iff] at next
    rw [eq]
    exact ⟨found,law,by rw [next]; rfl⟩
  refine ⟨v,code,hv,start,last,fun a ha => ⟨(one a ha).1,(one a ha).2.1⟩,?_⟩
  intro a ha
  induction a with
  | zero => simp [start]
  | succ a ih =>
    rw [(one a ha).2.2,ih (Nat.le_of_succ_le ha),Finset.sum_range_succ,Nat.add_assoc]

end Placed

#print axioms ordinary_program
#print axioms Placed.fetch
#print axioms Placed.pure_at
#print axioms Placed.bill

end CVPRelease.PivotFront
