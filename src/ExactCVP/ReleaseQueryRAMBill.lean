import ExactCVP.ReleaseQueryRAMCost

/-! # Exact bills for deterministic fragments placed in arbitrary programs -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm (Instr instructionCost step run_one)
open LinftySVP.Algorithm.Structured (Stmt fragment_seq fragment_ifPos fragment_whilePos)
open RSA.Machine.Primitives (coinFree)

variable {P : Program} {x y : State} {E : Finset ℕ} {t : Text}

/-- A relocated coin-free fragment contains only these deterministic opcodes. -/
def ordinary : Instr → Bool
  | .randBit _ | .halt => false
  | _ => true

theorem fragment_ordinary (c : Stmt) (pc : ℕ) (h : coinFree c = true) :
    ∀ i ∈ fragment ctl c pc, ordinary i = true := by
  induction c generalizing pc with
  | skip => simp [fragment, LinftySVP.Algorithm.Structured.locations]
  | atom op =>
    cases op <;> simp [fragment, LinftySVP.Algorithm.Structured.locations,
      LinftySVP.Algorithm.Structured.Event.instruction, instruction, ordinary, coinFree] at h ⊢
  | seq x y hx hy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [fragment_seq, List.forall_mem_append]
    exact ⟨hx _ a, hy _ b⟩
  | ifPos r yes no hy hn =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    simp only [fragment_ifPos, List.forall_mem_append]
    refine ⟨⟨⟨?_, hn _ b⟩, ?_⟩, hy _ a⟩ <;> simp [ordinary]
  | whilePos r body ih =>
    simp only [fragment_whilePos, List.forall_mem_append]
    refine ⟨⟨?_, ih _ h⟩, ?_⟩ <;> simp [ordinary]

theorem paid_step {i : Instr} (live : x.halted = false) (fetch : P[x.pc]? = some i)
    (ok : ordinary i = true) :
    ∃ y, run P 1 x = PMF.pure y ∧ y.time = x.time + instructionCost x.mem i := by
  rw [run_one]
  cases i <;> try contradiction
  all_goals
    simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch]
    exact ⟨_, rfl, rfl⟩

theorem billed (path : ExactRun W t x.mem u k E) (clean : coinFree (lowered t) = true)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered t) x.pc))
    (law : run P k x = PMF.pure y) (alive : y.halted = false) :
    DenomRAM.Billed P x y k := by
  have pay (j : ℕ) (hj : j < k) (v : State) (hv : v ∈ (run P j x).support) :
      ∃ i z, P[v.pc]? = some i ∧ run P 1 v = PMF.pure z ∧
        z.time = v.time + instructionCost v.mem i := by
    obtain ⟨i,inside,fetch⟩ := MatVec.fetch_local path rfl live here _ hj _ hv
    obtain ⟨z,next,cost⟩ := paid_step (MatVec.live_prefix law alive hj.le hv) fetch
      (fragment_ordinary _ _ clean i inside)
    exact ⟨i,z,fetch,next,cost⟩
  have paths (j : ℕ) : ∃ v, j ≤ k → run P j x = PMF.pure v := by
    induction j with
    | zero => exact ⟨x,fun _ => rfl⟩
    | succ j ih =>
      by_cases hj : j < k
      · obtain ⟨v,hv⟩ := ih
        obtain ⟨_,z,_,step,_⟩ := pay j hj v (by rw [hv hj.le]; simp)
        exact ⟨z,fun _ => by rw [run_add,hv hj.le,PMF.pure_bind,step]⟩
      · exact ⟨x,fun hk => (hj hk).elim⟩
  choose v hv using paths
  have mem (j : ℕ) (hj : j ≤ k) : v j ∈ (run P j x).support := by rw [hv j hj]; simp
  have zero : v 0 = x := (PMF.mem_support_pure_iff _ _).mp (mem 0 (Nat.zero_le _))
  have last : v k = y := (PMF.mem_support_pure_iff _ _).mp (law ▸ mem k le_rfl)
  let op := fun j => P[(v j).pc]?.getD .halt
  have step (j : ℕ) (hj : j < k) : P[(v j).pc]? = some (op j) ∧
      run P 1 (v j) = PMF.pure (v (j+1)) ∧
      (v (j+1)).time = (v j).time + instructionCost (v j).mem (op j) := by
    obtain ⟨i,z,fetch,next,cost⟩ := pay j hj _ (mem j hj.le)
    have eq : op j = i := by simp [op,fetch]
    have tail := hv (j+1) hj
    rw [run_add,hv j hj.le,PMF.pure_bind] at tail
    have same : v (j+1) = z := (PMF.mem_support_pure_iff _ _).mp
      (show v (j+1) ∈ (PMF.pure z).support by rw [← next,tail]; simp)
    exact ⟨by rw [eq,fetch],tail,by rw [same,eq,cost]⟩
  refine ⟨v,op,hv,zero,last,fun j hj => ⟨(step j hj).1,(step j hj).2.1⟩,?_⟩
  intro j hj
  induction j with
  | zero => simp [zero]
  | succ j ih =>
    rw [(step j hj).2.2, ih (Nat.le_of_succ_le hj), Finset.sum_range_succ, Nat.add_assoc]

#print axioms billed

end CVPRelease.QueryRAM
