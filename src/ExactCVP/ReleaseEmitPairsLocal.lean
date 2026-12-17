import ExactCVP.ReleaseRootPass
import ExactCVP.ReleasePackRows

/-!
# All reads above the control cell are observed

The statement includes direct operands and store pointers, using the RAM
read-cell function on the instruction fetched by the caller. It also gives
a live fetch at every proper prefix. These facts complement the observer,
which deliberately erases direct arithmetic and jumps.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

def Accounts (m : Memory) (op : Instr) : Prop :=
  ∀ q ∈ Burst.readCells m op, 256 < q → Chunks.indirect m (some op) = some (.read q (m q))

theorem accounts_lower (m : Memory) (op : Named.Op (Fin 256)) :
    Accounts m (op.lower bank 0).instruction := by
  cases op <;> simp [Accounts, Named.Op.lower, Op.instruction, Burst.readCells,
    Chunks.indirect, bank_address_zero]

def LocalSteps (P : Program) (s : State) (k : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j s).support, v.halted = false ∧
    ∃ op, P[v.pc]? = some op ∧ Accounts v.mem op

def LocalIn (t : Text) (m : Memory) (k : ℕ) : Prop :=
  ∀ P s, s.mem = m → s.halted = false → At P s.pc (fragment ctl (lowered t) s.pc) →
    LocalSteps P s k

variable {P : Program} {s v : State} {op : Instr} {m a : Memory} {t b : Text}
    {W : Window} {k j : ℕ}

theorem LocalSteps.single (live : s.halted = false) (fetch : P[s.pc]? = some op)
    (ok : Accounts s.mem op) : LocalSteps P s 1 := by
  intro i hi u hu
  obtain rfl := Nat.lt_one_iff.mp hi
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp (show u ∈ (PMF.pure s).support from hu)
  exact ⟨live, op, fetch, ok⟩

theorem LocalSteps.append (first : LocalSteps P s k) (runFirst : run P k s = PMF.pure v)
    (last : LocalSteps P v j) : LocalSteps P s (k+j) := by
  intro i hi y hy
  by_cases early : i < k
  · exact first i early y hy
  rw [show i = k+(i-k) by omega, run_add, runFirst, PMF.pure_bind] at hy
  exact last _ (by omega) y hy

theorem LocalSteps.back {target : ℕ} (live : s.halted = false)
    (code : At P s.pc [.const ctl 1, .jmpPos ctl target]) : LocalSteps P s 2 := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc+1]? = _
    simpa using code 1 (by simp)
  have step : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const P s ctl 1 live first]
  exact (LocalSteps.single live first (by simp [Accounts, Burst.readCells])).append step
    (LocalSteps.single rfl next (by simp [Accounts, Burst.readCells, show ctl = 256 from rfl]))

theorem LocalIn.seq (first : LocalIn t m k) (step : Steps W t m a k) (next : LocalIn b a j) :
    LocalIn (.seq t b) m (k+j) := by
  intro P s hm live code
  obtain ⟨v, mem, pc, alive, all⟩ := step s hm
  exact (first P s hm live code.first).append (all P live code.first _ le_rfl).run
    (next P v mem (alive live) (pc ▸ code.second))

theorem LocalIn.ops (os : Ops) (safe : safeBlock W os m) :
    LocalIn (block os) m os.length := by
  induction os generalizing m with
  | nil => intro _ _ _ _ _ i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons op os ih =>
    intro P s hm live code
    subst m
    let d := Deterministic.atom ctl (op.lower bank 0) safe.1
    have instr : P[s.pc]? = some (op.lower bank 0).instruction := by
      simpa [fragment, locations, Named.Stmt.lower, Event.instruction] using
        code.first 0 (by simp [Named.Stmt.lower, Stmt.size])
    rw [List.length_cons, Nat.add_comm]
    exact (LocalSteps.single live instr (accounts_lower s.mem op)).append (d.correct P s live code.first)
      (ih safe.2.2 P (d.result s) rfl (d.result_running s live) (d.result_pc s ▸ code.second))

theorem LocalIn.countdown {reg : Fin 256} {n cost : ℕ} {I : ℕ → Memory → Prop}
    (counter : ∀ j s, I j s → s reg.val = (j : ℤ))
    (stable : ∀ j s, I j s → I j (s.update ctl 1))
    (step : ∀ (i : Fin n) s, I (i.val+1) s →
      ∃ y, Steps W b s y cost ∧ LocalIn b s cost ∧ I i.val y) (start : I n m) :
    LocalIn (.whilePos reg b) m (n*(cost+3)+3) := by
  suffices aux : ∀ j ≤ n, ∀ z, I j z → LocalIn (.whilePos reg b) z (j*(cost+3)+3) from
    aux n le_rfl m start
  intro j
  induction j with
  | zero =>
    intro _ z inv P s hm live code
    have atLoop : At P s.pc (fragment ctl (.whilePos reg.val (lowered b)) s.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using code
    obtain ⟨test, exitCode, _, _⟩ := atLoop.whileParts
    let x := testState reg.val (s.pc+3) s
    have off : ¬0 < s.mem reg.val := by rw [hm, counter _ _ inv]; simp
    have pc : x.pc = s.pc+1 := by simp [x, testState_pc, off]
    have head := LocalSteps.single live test (by simp [Accounts, Burst.readCells])
    rw [Nat.zero_mul, Nat.zero_add]
    exact head.append (test_run live test) (LocalSteps.back (s := x) rfl (pc.symm ▸ exitCode))
  | succ j ih =>
    intro hj z inv P s hm live code
    have atLoop : At P s.pc (fragment ctl (.whilePos reg.val (lowered b)) s.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using code
    obtain ⟨test, _, branch, edge⟩ := atLoop.whileParts
    let x := testState reg.val (s.pc+3) s
    have on : 0 < s.mem reg.val := by rw [hm, counter _ _ inv]; omega
    have pc : x.pc = s.pc+3 := by simp [x, testState_pc, on]
    have atBody : At P x.pc (fragment ctl (lowered b) x.pc) := pc.symm ▸ branch
    obtain ⟨a, path, body, next⟩ := step ⟨j,hj⟩ z inv
    obtain ⟨y, mem, ypc, running, all⟩ := path x hm
    have backCode : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
      rw [ypc, pc]
      exact edge
    let r := transfer ctl s.pc y
    have backMem : r.mem = a.update ctl 1 := by rw [transfer_mem, mem]
    have backPC : r.pc = s.pc := transfer_pc ..
    have tail := ih (Nat.le_of_succ_le hj) _ (stable _ a next) P r backMem rfl (backPC.symm ▸ code)
    have head := LocalSteps.single live test (by simp [Accounts, Burst.readCells])
    rw [show (j+1)*(cost+3)+3 = 1+(cost+(2+(j*(cost+3)+3))) by rw [Nat.succ_mul]; omega]
    exact head.append (test_run live test)
      ((body P x hm rfl atBody).append (all P rfl atBody _ le_rfl).run
        ((LocalSteps.back (running rfl) backCode).append
          (run_transfer P ctl s.pc y (running rfl) backCode) tail))

#print axioms LocalIn.countdown

end CVPRelease.EmitPairs
