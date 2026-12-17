import ExactCVP.ReleaseShearMatrixRAMSpec

/-! # Counting the actual compiler transfers and loop tests -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

open LinftySVP.Algorithm (Instr constState run_one step_const run_add)

/-- Use independent weights for the three kinds of control instructions. -/
def weight (g c j : ℕ) : Instr → ℕ
  | .jmpPos r _ => if r = ctl then j else g
  | .const r _ => if r = ctl then c else 0
  | .add .. | .sub .. | .mul .. | .emod .. | .ediv .. | .load .. | .store .. | .randBit .. | .halt => 0

def Total (P : Program) (s : State) (k : ℕ) (f : Instr → ℕ) (b : ℕ) : Prop :=
  ∀ op : ℕ → Instr, (∀ i < k, ∃ v ∈ (run P i s).support, P[v.pc]? = some (op i)) →
    ∑ i ∈ Finset.range k, f (op i) = b

def Controls (t : Text) (m : Memory) (k n : ℕ) : Prop :=
  ∀ P s, s.mem = m → s.halted = false → At P s.pc (fragment ctl (lowered t) s.pc) →
    ∀ g c j, Total P s k (weight g c j) (n*(g+c+j))

variable {P : Program} {s z : State} {k l a b n d : ℕ} {f : Instr → ℕ}
  {m u : Memory} {t y : Text} {W : Window} {r : Fin 256}

theorem Total.add (h : Total P s k f a) (path : run P k s = PMF.pure z)
    (next : Total P z l f b) : Total P s (k+l) f (a+b) := by
  intro op atOp
  rw [Finset.sum_range_add,h op (fun i hi => atOp i (by omega))]
  exact congrArg (a + ·) (next (fun i => op (k+i)) (by
    intro i hi
    have step := atOp (k+i) (by omega)
    rwa [run_add,path,PMF.pure_bind] at step))

theorem Total.single {i : Instr} (eq : P[s.pc]? = some i) : Total P s 1 f (f i) := by
  intro op atOp
  obtain ⟨v,hv,fetch⟩ := atOp 0 (by decide)
  obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  simp [Option.some.inj (fetch.symm.trans eq)]

theorem Total.guard {target : ℕ} (r : Fin 256) (eq : P[s.pc]? = some (.jmpPos r.val target))
    (g c j : ℕ) : Total P s 1 (weight g c j) g := by
  have ne : r.val ≠ ctl := Nat.ne_of_lt r.isLt
  simpa only [weight,ite_eq_right ne] using (Total.single (s := s) (f := weight g c j) eq)

theorem Total.transfer {target : ℕ} (live : s.halted = false)
    (atPC : At P s.pc [.const ctl 1, .jmpPos ctl target]) (g c j : ℕ) :
    Total P s 2 (weight g c j) (c+j) := by
  have a : P[s.pc]? = some (.const ctl 1) := by simpa using atPC 0 (by simp)
  have b : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc + 1]? = _
    simpa using atPC 1 (by simp)
  have path : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one,step_const P s ctl 1 live a]
  exact (Total.single (s := s) (f := weight g c j) a).add path (Total.single b)

theorem Controls.seq (x : Controls t m k n) (path : Steps W t m u k)
    (h : Controls y u l d) : Controls (.seq t y) m (k+l) (n+d) := by
  intro P s hm live code g c j
  obtain ⟨z,mem,pc,alive,sp⟩ := path s hm
  rw [Nat.add_mul]
  exact (x P s hm live code.first g c j).add (sp P live code.first _ le_rfl).run
    (h P z mem (alive live) (pc ▸ code.second) g c j)

theorem Controls.atom (o : Named.Op (Fin 256)) : Controls (.atom o) m 1 0 := by
  intro P s _ _ code g c j
  have inst : P[s.pc]? = some (o.lower bank 0).instruction := by
    have h := code 0 (by simp [LinftySVP.Algorithm.Structured.fragment, LinftySVP.Algorithm.Structured.locations, Named.Stmt.lower])
    simpa [LinftySVP.Algorithm.Structured.fragment, LinftySVP.Algorithm.Structured.locations, LinftySVP.Algorithm.Structured.Event.instruction,
      Named.Stmt.lower] using h
  have zero : weight g c j (o.lower bank 0).instruction = 0 := by
    cases o <;> try rfl
    case const dst v =>
      simp [Named.Op.lower,instruction,weight,show dst.val ≠ ctl from Nat.ne_of_lt dst.isLt]
  simpa only [zero,Nat.zero_mul] using (Total.single (s := s) (f := weight g c j) inst)

theorem Controls.ofOps (os : Ops) (safe : safeBlock W os m) : Controls (block os) m os.length 0 := by
  induction os generalizing m with
  | nil =>
    intro P s _ _ _ g c j op _
    simp
  | cons o os ih =>
    simpa only [block,List.length_cons,Nat.add_comm 1] using
      (Controls.atom o).seq (Steps.atom o safe.1 safe.2.1) (ih safe.2.2)

theorem Controls.done (off : ¬0 < m r.val) : Controls (.whilePos r t) m 3 1 := by
  intro P s hm live code g c j
  have atLoop : At P s.pc (fragment ctl (.whilePos r.val (lowered t)) s.pc) := by
    simpa only [Named.Stmt.lower,bank_address_zero] using code
  obtain ⟨head,exitAt,_,_⟩ := atLoop.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,hm,off]
  have exitCode : At P x.pc [.const ctl 1,.jmpPos ctl (s.pc+(lowered t).size+5)] :=
    pc.symm ▸ exitAt
  rw [Nat.one_mul,Nat.add_assoc]
  exact (Total.guard (s := s) r head g c j).add (test_run live head)
    (Total.transfer (s := x) rfl exitCode g c j)

theorem Controls.more (on : 0 < m r.val) (path : Steps W t m u k) (first : Controls t m k 0)
    (rest : Controls (.whilePos r t) (u.update ctl 1) l n) :
    Controls (.whilePos r t) m (1+k+2+l) (n+1) := by
  intro P s hm live code g c j
  have atLoop : At P s.pc (fragment ctl (.whilePos r.val (lowered t)) s.pc) := by
    simpa only [Named.Stmt.lower,bank_address_zero] using code
  obtain ⟨head,_,atBody,atBack⟩ := atLoop.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,hm,on]
  have bodyCode : At P x.pc (fragment ctl (lowered t) x.pc) := pc.symm ▸ atBody
  obtain ⟨y,mem,ypc,alive,sp⟩ := path x hm
  have backCode : At P y.pc [.const ctl 1,.jmpPos ctl s.pc] := by
    rw [ypc,pc]
    exact atBack
  let z := transfer ctl s.pc y
  have zm : z.mem = u.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem,mem]
  have zp : z.pc = s.pc := transfer_pc ..
  have tail := (Total.transfer (alive rfl) backCode g c j).add
    (run_transfer P ctl s.pc y (alive rfl) backCode) (rest P z zm rfl (zp.symm ▸ code) g c j)
  have body := (first P x hm rfl bodyCode g c j).add (sp P rfl bodyCode _ le_rfl).run tail
  rw [Nat.succ_mul, Nat.add_comm (n*_)]
  simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_assoc] using
    (Total.guard (s := s) r head g c j).add (test_run live head) body


end CVPRelease.ShearMatrixRAM

