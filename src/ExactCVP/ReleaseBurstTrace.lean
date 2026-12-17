import ExactCVP.ReleaseBurstCode

/-!
# Relating every clock to physical RAM operands

We use the address observations of `Slots` and also certify that none of the
direct operands can name a high cell. The latter fact rules out a suppressed
ID being read by an arithmetic instruction or a jump.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

open Slots (Access observe blockAccess)

variable {P : Program} {s v : State} {xs ys : List Access} {op : Instr}
variable {w : Window} {m z : Memory} {t t' : Text}

/-- The memory sources of the operands, including the pointer itself. -/
def readCells (a : Memory) : Instr → List ℕ
  | .const _ _ | .randBit _ | .halt => []
  | .add _ x y | .sub _ x y | .mul _ x y | .ediv _ x y | .emod _ x y => [x,y]
  | .jmpPos r _ => [r]
  | .store p r => [p,r]
  | .load _ p => [p,(a p).toNat]

theorem readCells_operands (a : Memory) (instr : Instr) :
    operands a instr = match instr with
      | .const _ c => [c]
      | _ => (readCells a instr).map a := by
  cases instr <;> rfl

/-- Exactly the direct registers allowed to the text. -/
def LocalReg (x : ℕ) : Prop := (20 ≤ x ∧ x < 26) ∨ (200 ≤ x ∧ x < 206) ∨ x = 256

/-- Every read outside those registers is an observed indirect load. -/
def Accounts (a : Memory) (instr : Instr) : Prop :=
  ∀ x ∈ readCells a instr, ¬LocalReg x → observe a instr = .read x

def LocalOps (ops : Ops) : Prop :=
  ∀ o ∈ ops, ∀ a : Memory, Accounts a (o.lower bank 0).instruction

theorem accounts_jump (a : Memory) {r target : ℕ} (low : LocalReg r) :
    Accounts a (.jmpPos r target) := by
  simp [Accounts, readCells, low]

/-- Exact observations and direct operand protection on the same machine path. -/
def Recorded (P : Program) (s : State) (xs : List Access) : Prop :=
  ∀ j (hj : j < xs.length), ∃ v op, run P j s = PMF.pure v ∧ v.halted = false ∧
    P[v.pc]? = some op ∧ observe v.mem op = xs[j] ∧ Accounts v.mem op

def TraceIn (t : Text) (m : Memory) (xs : List Access) : Prop :=
  ∀ P s, s.mem = m → s.halted = false → At P s.pc (fragment ctl (lowered t) s.pc) →
    Recorded P s xs

theorem Recorded.observed (h : Recorded P s xs) : Slots.Observed P s xs := by
  intro j hj
  obtain ⟨v,o,path,live,fetch,obs,_⟩ := h j hj
  exact ⟨v,o,path,live,fetch,obs⟩

theorem Recorded.at_clock (h : Recorded P s xs) {j : ℕ} (hj : j < xs.length)
    (hv : v ∈ (run P j s).support) (fetch : P[v.pc]? = some op) :
    observe v.mem op = xs[j] ∧ Accounts v.mem op := by
  obtain ⟨a,o,path,_,instr,obs,low⟩ := h j hj
  rw [path] at hv
  obtain rfl : v = a := (PMF.mem_support_pure_iff _ _).mp hv
  obtain rfl := Option.some.inj (fetch.symm.trans instr)
  exact ⟨obs,low⟩

theorem Recorded.cons (live : s.halted = false) (atPC : P[s.pc]? = some op)
    (low : Accounts s.mem op) (step : run P 1 s = PMF.pure v) (tail : Recorded P v xs) :
    Recorded P s (observe s.mem op :: xs) := by
  intro k hk
  cases k with
  | zero => exact ⟨s,op,rfl,live,atPC,rfl,low⟩
  | succ j =>
    obtain ⟨u,i,path,alive,fetch,effect,acc⟩ := tail j (by simpa using hk)
    refine ⟨u,i,?_,alive,fetch,effect,acc⟩
    rw [Nat.add_comm, run_add, step, PMF.pure_bind, path]

theorem Recorded.append (left : Recorded P s xs) (path : run P xs.length s = PMF.pure v)
    (right : Recorded P v ys) : Recorded P s (xs ++ ys) := by
  intro j hj
  by_cases early : j < xs.length
  · rw [List.getElem_append_left early]
    exact left j early
  · rw [List.getElem_append_right (by omega)]
    obtain ⟨u,i,tail,alive,fetch,effect,acc⟩ := right (j-xs.length) (by
      rw [List.length_append] at hj
      omega)
    refine ⟨u,i,?_,alive,fetch,effect,acc⟩
    rw [show j = xs.length+(j-xs.length) by omega, run_add, path, PMF.pure_bind, tail]

theorem Recorded.transfer {target : ℕ} (live : s.halted = false)
    (atPC : At P s.pc [.const ctl 1, .jmpPos ctl target]) :
    Recorded P s [.other, .other] := by
  have head : P[s.pc]? = some (.const ctl 1) := by simpa using atPC 0 (by simp)
  have jump : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc+1]? = _
    simpa using atPC 1 (by simp)
  have first : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const P s ctl 1 live head]
  refine Recorded.cons live head (by simp [Accounts,readCells]) first ?_
  intro k hk
  obtain rfl := Nat.lt_one_iff.mp hk
  exact ⟨_,_,rfl,rfl,jump,rfl,accounts_jump _ (Or.inr (Or.inr rfl))⟩

theorem TraceIn.seq (first : TraceIn t m xs) (step : Steps w t m z xs.length)
    (second : TraceIn t' z ys) : TraceIn (.seq t t') m (xs ++ ys) := by
  intro P s hm live atPC
  obtain ⟨v,mem,pc,alive,all⟩ := step s hm
  exact (first P s hm live atPC.first).append (all P live atPC.first _ le_rfl).run
    (second P v mem (alive live) (pc ▸ atPC.second))

theorem block_trace (ops : Ops) (safe : safeBlock w ops m) (localOps : LocalOps ops) :
    TraceIn (block ops) m (blockAccess ops m) := by
  induction ops generalizing m with
  | nil => intro _ _ _ _ _ k hk; simp [blockAccess] at hk
  | cons op ops ih =>
    intro P s hm live atPC
    subst m
    let d := Deterministic.atom ctl (op.lower bank 0) safe.1
    have instr : P[s.pc]? = some (op.lower bank 0).instruction := by
      simpa [fragment, locations, Named.Stmt.lower, Event.instruction] using
        atPC.first 0 (by simp [Named.Stmt.lower, Stmt.size])
    refine Recorded.cons live instr (localOps op List.mem_cons_self _) (d.correct P s live atPC.first) ?_
    exact ih safe.2.2 (fun o ho => localOps o (List.mem_cons_of_mem _ ho)) P (d.result s) rfl (d.result_running s live) ((d.result_pc s) ▸ atPC.second)

variable {r : Fin 256} {body : Text}

theorem trace_done (low : LocalReg r.val) (off : ¬0 < m r.val) :
    TraceIn (.whilePos r body) m [.other,.other,.other] := by
  intro P s hm live atPC
  have code : At P s.pc (fragment ctl (.whilePos r.val (lowered body)) s.pc) := by
    simpa only [Named.Stmt.lower, bank_address_zero] using atPC
  obtain ⟨test,exitAt,_,_⟩ := code.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,hm,off]
  exact Recorded.cons live test (accounts_jump _ low) (test_run live test)
    (Recorded.transfer (s := x) rfl (pc.symm ▸ exitAt))

theorem trace_more (low : LocalReg r.val) (on : 0 < m r.val) (first : TraceIn body m xs)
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
  exact Recorded.cons live test (accounts_jump _ low) (test_run live test)
    ((first P x hm rfl bodyAt).append (all P rfl bodyAt _ le_rfl).run
      ((Recorded.transfer (running rfl) edge).append (run_transfer _ _ _ _ (running rfl) edge)
        (rest P back backMem rfl loopAt)))

end CVPRelease.Burst

