import ExactCVP.ReleaseSlotsLoop

/-!
# Indirect accesses on actual machine paths

An observation records the effective address of each load or store. All
other instructions, including tests and transfers, occupy one clock each.
The observations below are read from the caller's code and the state reached
by the actual RAM run at each clock.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Slots

inductive Access where
  | read (address : ℕ)
  | write (address : ℕ)
  | other

def observe (m : Memory) : Instr → Access
  | .load _ p => .read (m p).toNat
  | .store p _ => .write (m p).toNat
  | _ => .other

/-- Every clock has a deterministic live state and the indicated actual opcode effect. -/
def Observed (P : Program) (s : State) (xs : List Access) : Prop :=
  ∀ k (hk : k < xs.length), ∃ v op, run P k s = PMF.pure v ∧ v.halted = false ∧
    P[v.pc]? = some op ∧ observe v.mem op = xs[k]

def TraceIn (t : Text) (m : Memory) (xs : List Access) : Prop :=
  ∀ P s, s.mem = m → s.halted = false → At P s.pc (fragment ctl (lowered t) s.pc) →
    Observed P s xs

variable {P : Program} {s v : State} {xs ys : List Access} {op : Instr}
variable {w : Window} {m z : Memory} {t t' : Text}

theorem Observed.cons (live : s.halted = false) (atPC : P[s.pc]? = some op)
    (step : run P 1 s = PMF.pure v) (tail : Observed P v xs) :
    Observed P s (observe s.mem op :: xs) := by
  intro k hk
  cases k with
  | zero => exact ⟨s,op,rfl,live,atPC,rfl⟩
  | succ j =>
    obtain ⟨u,i,path,alive,fetch,effect⟩ := tail j (by simpa using hk)
    refine ⟨u,i,?_,alive,fetch,effect⟩
    rw [Nat.add_comm, run_add, step, PMF.pure_bind, path]

theorem Observed.append (left : Observed P s xs) (path : run P xs.length s = PMF.pure v)
    (right : Observed P v ys) : Observed P s (xs ++ ys) := by
  intro j hj
  by_cases early : j < xs.length
  · rw [List.getElem_append_left early]
    exact left j early
  · rw [List.getElem_append_right (by omega)]
    obtain ⟨u,i,tail,alive,fetch,effect⟩ := right (j-xs.length) (by
      rw [List.length_append] at hj
      omega)
    refine ⟨u,i,?_,alive,fetch,effect⟩
    rw [show j = xs.length+(j-xs.length) by omega, run_add, path, PMF.pure_bind, tail]

theorem Observed.transfer {target : ℕ} (live : s.halted = false)
    (atPC : At P s.pc [.const ctl 1, .jmpPos ctl target]) :
    Observed P s [.other, .other] := by
  have head : P[s.pc]? = some (.const ctl 1) := by simpa using atPC 0 (by simp)
  have jump : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc+1]? = _
    simpa using atPC 1 (by simp)
  have first : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const P s ctl 1 live head]
  refine Observed.cons (op := .const ctl 1) live head first ?_
  intro k hk
  obtain rfl := Nat.lt_one_iff.mp hk
  exact ⟨_,_,rfl,rfl,jump,rfl⟩

theorem TraceIn.seq (first : TraceIn t m xs) (step : Steps w t m z xs.length)
    (second : TraceIn t' z ys) : TraceIn (.seq t t') m (xs ++ ys) := by
  intro P s hm live atPC
  obtain ⟨v,mem,pc,alive,all⟩ := step s hm
  exact (first P s hm live atPC.first).append (all P live atPC.first _ le_rfl).run
    (second P v mem (alive live) (pc ▸ atPC.second))

/-- Interpret only the address observations of a straight-line block. -/
noncomputable def blockAccess : Ops → Memory → List Access
  | [], _ => []
  | op :: ops, m => observe m (op.lower bank 0).instruction ::
      blockAccess ops ((op.lower bank 0).eval m false)

theorem block_trace (ops : Ops) (clean : coinFree (lowered (block ops)) = true) (m : Memory) :
    TraceIn (block ops) m (blockAccess ops m) := by
  induction ops generalizing m with
  | nil => intro _ _ _ _ _ k hk; simp [blockAccess] at hk
  | cons op ops ih =>
    change (coinFree (.atom (op.lower bank 0)) && coinFree (lowered (block ops))) = true at clean
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp clean
    have det : ∀ d, op.lower bank 0 ≠ .fairBit d := by
      rintro d eq
      rw [eq] at head
      contradiction
    intro P s hm live atPC
    subst m
    let d := Deterministic.atom ctl (op.lower bank 0) det
    have instr : P[s.pc]? = some (op.lower bank 0).instruction := by
      simpa [fragment, locations, Named.Stmt.lower, Event.instruction] using atPC.first 0 (by simp [Named.Stmt.lower, Stmt.size])
    refine Observed.cons live instr (d.correct P s live atPC.first) ?_
    exact ih tail _ P (d.result s) rfl (d.result_running s live)
      ((d.result_pc s) ▸ atPC.second)

variable {r : Fin 256} {body : Text}

theorem trace_done (off : ¬0 < m r.val) :
    TraceIn (.whilePos r body) m [.other,.other,.other] := by
  intro P s hm live atPC
  have code : At P s.pc (fragment ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using atPC
  obtain ⟨test,exitAt,_,_⟩ := code.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,hm,off]
  exact Observed.cons live test (test_run live test)
    (Observed.transfer (s := x) rfl (pc.symm ▸ exitAt))

theorem trace_more (on : 0 < m r.val) (first : TraceIn body m xs)
    (step : Steps w body m z xs.length)
    (rest : TraceIn (.whilePos r body) (z.update ctl 1) ys) :
    TraceIn (.whilePos r body) m (.other :: (xs ++ ([.other,.other] ++ ys))) := by
  intro P s hm live atPC
  have code : At P s.pc (fragment ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using atPC
  obtain ⟨test,_,branch,backAt⟩ := code.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x,testState_pc,hm,on]
  have bodyAt : At P x.pc (fragment ctl (lowered body) x.pc) := pc.symm ▸ branch
  obtain ⟨y,mem,ypc,running,all⟩ := step x hm
  have edge : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [ypc,pc]
    exact backAt
  let back := transfer ctl s.pc y
  have backMem : back.mem = z.update ctl 1 := by rw [transfer_mem,mem]
  have backPC : back.pc = s.pc := transfer_pc ..
  have loopAt : At P back.pc (fragment ctl (lowered (.whilePos r body)) back.pc) :=
    backPC.symm ▸ atPC
  exact Observed.cons live test (test_run live test)
    ((first P x hm rfl bodyAt).append (all P rfl bodyAt _ le_rfl).run
      ((Observed.transfer (running rfl) edge).append (run_transfer _ _ _ _ (running rfl) edge)
        (rest P back backMem rfl loopAt)))

end CVPRelease.Slots
