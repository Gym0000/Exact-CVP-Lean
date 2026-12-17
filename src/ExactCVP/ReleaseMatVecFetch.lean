import ExactCVP.ReleaseMatVecRaw

/-! # Locality of instruction fetch for any returning text

Run the placement-polymorphic proof also in a program padded with halt
instructions and ending immediately after the fragment. An early escape
would give a halted state at return. Transfer the resulting fetch range
back to the caller by induction on supported execution prefixes.
-/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

open Chunks (indirect)

variable {P : Program} {t : Text} {s u : Memory} {k : ℕ} {W : Window}
  {E : Finset ℕ} {z : State}

theorem live_prefix {last : State} (path : run P k z = PMF.pure last)
    (alive : last.halted = false) {j : ℕ} (hj : j ≤ k)
    {v : State} (hv : v ∈ (run P j z).support) : v.halted = false := by
  by_contra bad
  have halt : v.halted = true := by simpa using bad
  have h : v ∈ (run P k z).support := by
    rw [← Nat.add_sub_of_le hj, run_add, PMF.mem_support_bind_iff]
    exact ⟨v, hv, by rw [run_halted P _ v halt, PMF.mem_support_pure_iff]⟩
  rw [path, PMF.mem_support_pure_iff] at h
  exact bad (h.symm ▸ alive)

theorem fetch_local (path : ExactRun W t s u k E) (mem : z.mem = s)
    (live : z.halted = false) (code : At P z.pc (fragment ctl (lowered t) z.pc)) :
    ∀ j < k, ∀ v ∈ (run P j z).support,
      ∃ i ∈ fragment ctl (lowered t) z.pc, P[v.pc]? = some i := by
  let C := fragment ctl (lowered t) z.pc
  let Q : Program := List.replicate z.pc .halt ++ C
  have placed : At Q z.pc C := by
    intro i _
    simp [Q, List.getElem?_append_right]
  obtain ⟨last, _, _, alive, spans⟩ := path.steps z mem
  have hQ := (spans Q live placed _ le_rfl).run
  have inside (j : ℕ) (hj : j < k) (v : State) (hv : v ∈ (run Q j z).support) :
      z.pc ≤ v.pc ∧ v.pc < z.pc + C.length := by
    have running := live_prefix hQ (alive live) hj.le hv
    have no (y : State) (hy : y.halted = true) (st : step Q v = PMF.pure y) : False := by
      have memy : y ∈ (run Q (j+1) z).support := by
        rw [run_add, PMF.mem_support_bind_iff]
        exact ⟨v, hv, by rw [run_one, st, PMF.mem_support_pure_iff]⟩
      have := live_prefix hQ (alive live) hj memy
      simp [hy] at this
    constructor
    · by_contra! lt
      have fetch : Q[v.pc]? = some .halt := by
        rw [show Q = _ ++ C from rfl, List.getElem?_append_left (by simpa using lt)]
        simp [lt]
      exact no _ rfl (step_halt _ _ running fetch)
    · by_contra! ge
      have fetch : Q[v.pc]? = none := List.getElem?_eq_none (by simpa [Q] using ge)
      apply no {v with halted := true} rfl
      simp [step, FasterSVP.RAM.step, running, fetch]
  have agree (j : ℕ) (hj : j < k) (v : State) (hv : v ∈ (run Q j z).support) :
      P[v.pc]? = Q[v.pc]? ∧ ∃ i ∈ C, P[v.pc]? = some i := by
    obtain ⟨lo, hi⟩ := inside j hj v hv
    have idx : v.pc - z.pc < C.length := by omega
    have a := code (v.pc-z.pc) idx
    have b := placed (v.pc-z.pc) idx
    rw [Nat.add_sub_of_le lo] at a b
    exact ⟨a.trans b.symm, _, List.getElem_mem idx, a.trans (List.getElem?_eq_getElem idx)⟩
  have transferSupport (j : ℕ) (hj : j ≤ k) (v : State) (hv : v ∈ (run P j z).support) :
      v ∈ (run Q j z).support := by
    induction j generalizing v with
    | zero => exact hv
    | succ j ih =>
      rw [run_add, PMF.mem_support_bind_iff] at hv ⊢
      obtain ⟨y, hy, h⟩ := hv
      have yQ := ih (by omega) y hy
      have eq : step P y = step Q y := by
        unfold step FasterSVP.RAM.step
        rw [(agree _ hj y yQ).1]
      rw [run_one, eq] at h
      exact ⟨y, yQ, by rw [run_one]; exact h⟩
  exact fun j hj v hv => (agree j hj v (transferSupport j hj.le v hv)).2

/-- Every directly addressed cell is in the register bank or the control slot.
Evaluating the address list at zero turns the extra indirect address into zero. -/
theorem direct_low (t : Text) (pc : ℕ) :
    ∀ i ∈ fragment ctl (lowered t) pc, ∀ j ∈ memoryAddresses 0 i, j ≤ 256 := by
  unfold fragment
  rw [List.forall_mem_map]
  induction t generalizing pc with
  | skip => simp [Named.Stmt.lower, locations]
  | atom op =>
    cases op <;> simp [Named.Stmt.lower, locations, Event.instruction, Named.Op.lower,
      Op.instruction, memoryAddresses]
  | seq x y hx hy =>
    simp only [Named.Stmt.lower, locations, List.forall_mem_append]
    exact ⟨hx _, hy _⟩
  | ifPos r yes no hy hn =>
    simp only [Named.Stmt.lower, locations, List.forall_mem_append]
    refine ⟨⟨⟨?_, hn _⟩, ?_⟩, hy _⟩ <;>
      simp [Event.instruction, Op.instruction, memoryAddresses, show ctl = 256 from rfl]
  | whilePos r body ih =>
    simp only [Named.Stmt.lower, locations, List.forall_mem_append]
    refine ⟨⟨?_, ih _⟩, ?_⟩ <;>
      simp [Event.instruction, Op.instruction, memoryAddresses, show ctl = 256 from rfl]

theorem zero_addresses {i : Instr} {r m : ℕ}
    (lo : ∀ j ∈ memoryAddresses 0 i, j ≤ 256) (obs : ZeroStore r m (indirect s (some i))) :
    ∀ j ∈ memoryAddresses s i, j ≤ 256 ∨ j ∈ rg r m := by
  cases i <;> simp [memoryAddresses, indirect, ZeroStore] at lo obs ⊢ <;> try tauto
  obtain ⟨⟨k, addr⟩, _⟩ := obs
  omega

#print axioms fetch_local
#print axioms direct_low

end CVPRelease.MatVec
