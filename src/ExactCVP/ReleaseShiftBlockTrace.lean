import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseSetupCounters

/-!
# Width of every fetched operand

The standard span supplies the charged clock bound and compiler address
bounds. Here we also retain the operands of indirect transfers and jumps.
All statements are about the program containing the actual fragment.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {t b : Text} {k j : ℕ}
    {P : Program} {s v : State} {r : Fin 256}

/-- Operand bounds without a hypothesis on any unread word. -/
def Reads (W : Window) (P : Program) (s : State) (k : ℕ) : Prop :=
  AtSteps P k s fun mem i => ∀ z ∈ operands mem i, bits z ≤ (W.env 0).width

def ReadsIn (W : Window) (t : Text) (m : Memory) (k : ℕ) : Prop :=
  ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) → Reads W P s k

theorem Reads.append (path : run P k s = PMF.pure v)
    (h : Reads W P s k) (g : Reads W P v j) : Reads W P s (k+j) := by
  intro a ha y hy live i fetch
  by_cases earlier : a < k
  · exact h a earlier y hy live i fetch
  · rw [show a = k+(a-k) by omega, run_add, path, PMF.pure_bind] at hy
    exact g (a-k) (by omega) y hy live i fetch

theorem Reads.single {i : Instr} (atPC : P[s.pc]? = some i)
    (ok : ∀ z ∈ operands s.mem i, bits z ≤ (W.env 0).width) : Reads W P s 1 := by
  intro a ha y hy _ op fetch
  obtain rfl := Nat.lt_one_iff.mp ha
  obtain rfl : y = s := (PMF.mem_support_pure_iff _ _).mp hy
  exact (Option.some.inj (atPC.symm.trans fetch)) ▸ ok

theorem Reads.jump {a target : ℕ} (atPC : P[s.pc]? = some (.jmpPos a target))
    (wide : bits (s.mem a) ≤ (W.env 0).width) : Reads W P s 1 :=
  Reads.single atPC (by simp [operands, wide])

theorem Reads.back {target : ℕ} (live : s.halted = false)
    (atPC : At P s.pc [.const ctl 1, .jmpPos ctl target]) : Reads W P s 2 := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := by
    change 1 ≤ _
    simp [Window.env]
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using atPC 0 (by simp)
  have second : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc+1]? = _
    simpa using atPC 1 (by simp)
  exact Reads.append (k := 1) (j := 1) (by rw [run_one, step_const P s ctl 1 live first])
    (Reads.single first (by simp [operands, one]))
    (Reads.jump second (by simpa [constState, FasterSVP.RAM.State.advance] using one))

theorem ReadsIn.seq (path : Steps W t m u k)
    (h : ReadsIn W t m k) (g : ReadsIn W b u j) : ReadsIn W (.seq t b) m (k+j) := by
  intro P s hm live placed
  obtain ⟨v,hv,pc,running,span⟩ := path s hm
  exact Reads.append (span P live placed.first _ le_rfl).run (h P s hm live placed.first)
    (g P v hv (running live) (pc ▸ placed.second))

theorem ReadsIn.atom {op : Named.Op (Fin 256)} (safe : safeOp W m (op.lower bank 0)) :
    ReadsIn W (.atom op) m 1 := by
  intro P s hm _ placed
  have atPC : P[s.pc]? = some (op.lower bank 0).instruction := by
    simpa [fragment, locations, Named.Stmt.lower, Event.instruction] using
      placed 0 (by simp [fragment, locations, Named.Stmt.lower])
  exact Reads.single atPC (by rw [hm]; exact safe.2)

theorem ReadsIn.ops (ops : Ops) (safe : safeBlock W ops m) :
    ReadsIn W (block ops) m ops.length := by
  induction ops generalizing m with
  | nil =>
    intro _ _ _ _ _ a ha
    exact False.elim (Nat.not_lt_zero a ha)
  | cons op ops ih =>
    simpa only [block, List.length_cons, Nat.add_comm 1] using
      ReadsIn.seq (Steps.atom op safe.1 safe.2.1) (ReadsIn.atom safe.2.1) (ih safe.2.2)

theorem ReadsIn.done (off : ¬ 0 < m r.val) (wide : bits (m r.val) ≤ (W.env 0).width) :
    ReadsIn W (.whilePos r b) m 3 := by
  intro P s hm live placed
  have loop : At P s.pc (fragment ctl (.whilePos r.val (lowered b)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head,exitAt,_,_⟩ := loop.whileParts
  let y := testState r.val (s.pc+3) s
  have pc : y.pc = s.pc+1 := by simp [y, testState_pc, hm, off]
  have back : At P y.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered b).size+5)] := pc.symm ▸ exitAt
  exact Reads.append (test_run live head) (Reads.jump head (by rwa [hm]))
    (Reads.back (s := y) rfl back)

theorem ReadsIn.more (on : 0 < m r.val) (wide : bits (m r.val) ≤ (W.env 0).width)
    (path : Steps W b m u k) (h : ReadsIn W b m k)
    (rest : ReadsIn W (.whilePos r b) (u.update ctl 1) j) :
    ReadsIn W (.whilePos r b) m (1+k+2+j) := by
  intro P s hm live placed
  have loop : At P s.pc (fragment ctl (.whilePos r.val (lowered b)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using placed
  obtain ⟨head,_,bodyAt,endAt⟩ := loop.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, testState_pc, hm, on]
  have code : At P x.pc (fragment ctl (lowered b) x.pc) := pc.symm ▸ bodyAt
  obtain ⟨y,hy,ypc,running,span⟩ := path x hm
  have back : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by rw [ypc,pc]; exact endAt
  let v := transfer ctl s.pc y
  have mem : v.mem = u.update ctl 1 := by rw [transfer_mem,hy]
  have eq : v.pc = s.pc := transfer_pc ..
  have again : At P v.pc (fragment ctl (lowered (.whilePos r b)) v.pc) := eq.symm ▸ placed
  have first : Reads W P s 1 := Reads.jump head (by rwa [hm])
  simpa only [Nat.add_assoc] using
    Reads.append (test_run live head) first
      (Reads.append (span P rfl code _ le_rfl).run (h P x hm rfl code)
        (Reads.append (run_transfer P ctl s.pc y (running rfl) back)
          (Reads.back (running rfl) back) (rest P v mem rfl again)))

end CVPRelease.ShiftBlock
