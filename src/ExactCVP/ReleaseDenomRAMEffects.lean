import ExactCVP.ReleaseDenomRAMPlaced

/-!
# Recording every real write, including transient arithmetic values

A record gives both the write target of the fetched opcode and the exact
memory after a single charged instruction. This permits bounds on words
that do not survive to the end of their basic block.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {P : Program} {x y : State} {W : Window} {m u : Memory}
  {s dst l w : ℕ} {q : Fin l → Pair}

abbrev Effect := Option (ℕ × ℤ)

noncomputable def effectMem (m : Memory) : Effect → Memory
  | none => m
  | some (a,v) => m.update a v

/-- This statement is about the placed program at the current PC. -/
def Fires (P : Program) (x : State) (e : Effect) : Prop :=
  ∃ i y, P[x.pc]? = some i ∧ writeTarget x.mem i = e.map Prod.fst ∧
    run P 1 x = PMF.pure y ∧ y.mem = effectMem x.mem e ∧
    y.time = x.time + instructionCost x.mem i

def Records (P : Program) (x : State) (es : List Effect) : Prop :=
  ∀ k (hk : k < es.length), ∀ v ∈ (run P k x).support, Fires P v es[k]

def Recorded (t : Text) (m : Memory) (es : List Effect) : Prop :=
  ∀ (P : Program) (x : State), x.mem = m → x.halted = false →
    At P x.pc (fragment ctl (lowered t) x.pc) → Records P x es

variable {es fs : List Effect} {t b : Text} {E : Finset ℕ} {j : ℕ}

theorem Fires.single {e : Effect} (h : Fires P x e) : Records P x [e] := by
  intro k hk v hv
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  obtain rfl : v = x := (PMF.mem_support_pure_iff _ _).mp hv
  exact h

theorem Records.append (first : Records P x es)
    (path : run P es.length x = PMF.pure y) (second : Records P y fs) :
    Records P x (es ++ fs) := by
  intro k hk v hv
  rw [List.length_append] at hk
  by_cases h : k < es.length
  · rw [List.getElem_append_left h]
    exact first k h v hv
  · have ge := le_of_not_gt h
    rw [List.getElem_append_right ge]
    rw [← Nat.add_sub_of_le ge, run_add, path, PMF.pure_bind] at hv
    exact second _ (by omega) v hv

theorem Records.test {r target : ℕ} (live : x.halted = false)
    (fetch : P[x.pc]? = some (.jmpPos r target)) : Records P x [none] := by
  apply Fires.single
  exact ⟨_, _, fetch, rfl, test_run live fetch, rfl, rfl⟩

theorem Records.back {target : ℕ} (live : x.halted = false)
    (here : At P x.pc [.const ctl 1, .jmpPos ctl target]) :
    Records P x [some (256,1), none] := by
  have head : P[x.pc]? = some (.const ctl 1) := by simpa using here 0 (by simp)
  have tail : P[(LinftySVP.Algorithm.constState x ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[x.pc+1]? = _
    simpa using here 1 (by simp)
  have step : run P 1 x = PMF.pure (LinftySVP.Algorithm.constState x ctl 1) := by
    rw [LinftySVP.Algorithm.run_one, LinftySVP.Algorithm.step_const P x ctl 1 live head]
  have first : Fires P x (some (256,1)) := ⟨_, _, head, rfl, step, rfl, rfl⟩
  exact first.single.append step (Records.test rfl tail)

/-- One record per straight-line instruction. -/
noncomputable def effects : Ops → Memory → List Effect
  | [], _ => []
  | op :: ops, m =>
      let o := op.lower bank 0
      let u := o.eval m false
      let a := o.writeAddress m
      some (a,u a) :: effects ops u

theorem Recorded.block_ops (ops : Ops) (det : ∀ op ∈ ops, ∀ d, op.lower bank 0 ≠ .fairBit d)
    (eq : effects ops m = es) : Recorded (block ops) m es := by
  subst es
  rintro P x rfl live here
  induction ops generalizing x with
  | nil => intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
  | cons op ops ih =>
    let o := op.lower bank 0
    let c := Deterministic.atom ctl o (det op List.mem_cons_self)
    have atOp : At P x.pc (fragment ctl (.atom o) x.pc) := here.first
    have fetch : P[x.pc]? = some o.instruction := by
      exact atOp 0 (by change 0 < 1; decide)
    have target (a : LinftySVP.Algorithm.Structured.Op) :
        writeTarget x.mem a.instruction = some (a.writeAddress x.mem) := by cases a <;> rfl
    have mem (a : LinftySVP.Algorithm.Structured.Op) :
        a.eval x.mem false = x.mem.update (a.writeAddress x.mem)
          (a.eval x.mem false (a.writeAddress x.mem)) := by
      cases a <;> simp [eval, writeAddress, Finsupp.update_apply]
    have first : Fires P x (some (o.writeAddress x.mem, o.eval x.mem false (o.writeAddress x.mem))) :=
      ⟨_, _, fetch, target o, c.correct P x live atOp, mem o, rfl⟩
    have tail : At P (c.result x).pc (fragment ctl (lowered (block ops)) (c.result x).pc) :=
      here.second
    exact first.single.append (c.correct P x live atOp)
      (ih (fun a ha => det a (List.mem_cons_of_mem _ ha)) (c.result x) (c.result_running x live) tail)

theorem Recorded.seq (first : Recorded t m es) (path : ExactRun W t m u j E)
    (len : es.length = j) (second : Recorded b u fs) : Recorded (.seq t b) m (es ++ fs) := by
  intro P x hm live here
  obtain ⟨y, hy, pc, running, spans⟩ := path.steps x hm
  have law := (spans P live here.first _ le_rfl).run
  exact (first P x hm live here.first).append (len.symm ▸ law)
    (second P y hy (running live) (pc ▸ here.second))

/-- Tests have no target. Each back edge and the final exit write control. -/
def loopEffects {n : ℕ} (f : Fin n → List Effect) : (k : ℕ) → k ≤ n → List Effect
  | 0, _ => [none, some (256,1), none]
  | k+1, hk => [none] ++ (f ⟨k,hk⟩ ++
      ([some (256,1), none] ++ loopEffects f k (Nat.le_of_succ_le hk)))

theorem loopEffects_length {n : ℕ} {f : Fin n → List Effect}
    (len : ∀ i, (f i).length = j) (k : ℕ) (hk : k ≤ n) :
    (loopEffects f k hk).length = k*(j+3)+3 := by
  induction k with
  | zero => simp [loopEffects]
  | succ k ih =>
    rw [loopEffects, List.length_append, List.length_append, List.length_append, len, ih, Nat.succ_mul]
    simp only [List.length_cons, List.length_nil]
    omega

theorem Recorded.countdown {reg : Fin 256} {n : ℕ} {f : Fin n → List Effect}
    {I : ℕ → Memory → Prop} (len : ∀ i, (f i).length = j)
    (counter : ∀ k a, I k a → a reg.val = (k : ℤ))
    (stable : ∀ k a, I k a → I k (a.update ctl 1))
    (step : ∀ k a, k < n → I (k+1) a → ∃ z, ExactRun W b a z j E ∧ I k z)
    (body : ∀ (i : Fin n) a, I (i.val+1) a → Recorded b a (f i))
    (start : I n m) : Recorded (.whilePos reg b) m (loopEffects f n le_rfl) := by
  intro P x hm live here
  suffices loop : ∀ k (hk : k ≤ n) (v : State), I k v.mem → v.halted = false →
      At P v.pc (fragment ctl (lowered (.whilePos reg b)) v.pc) →
      Records P v (loopEffects f k hk) from loop n le_rfl x (hm.symm ▸ start) live here
  intro k
  induction k with
  | zero =>
    intro _ v inv running codeAt
    have atLoop : At P v.pc (fragment ctl (.whilePos reg.val (lowered b)) v.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using codeAt
    obtain ⟨head, exitAt, _, _⟩ := atLoop.whileParts
    let a := testState reg.val (v.pc+3) v
    have off : ¬0 < v.mem reg.val := by rw [counter _ _ inv]; simp
    have pc : a.pc = v.pc+1 := by simp [a, LinftySVP.Algorithm.Structured.testState_pc, off]
    have exit : At P a.pc [.const ctl 1, .jmpPos ctl (v.pc+(lowered b).size+5)] := pc.symm ▸ exitAt
    exact (Records.test running head).append (test_run running head) (Records.back rfl exit)
  | succ k ih =>
    intro hk v inv running codeAt
    have atLoop : At P v.pc (fragment ctl (.whilePos reg.val (lowered b)) v.pc) := by
      simpa only [Named.Stmt.lower, bank_address_zero] using codeAt
    obtain ⟨head, _, atBody, atBack⟩ := atLoop.whileParts
    let a := testState reg.val (v.pc+3) v
    have on : 0 < v.mem reg.val := by rw [counter _ _ inv]; omega
    have pc : a.pc = v.pc+3 := by simp [a, LinftySVP.Algorithm.Structured.testState_pc, on]
    have pos : At P a.pc (fragment ctl (lowered b) a.pc) := pc.symm ▸ atBody
    have middle := body ⟨k,hk⟩ v.mem inv P a rfl rfl pos
    obtain ⟨d, path, next⟩ := step k v.mem hk inv
    obtain ⟨y, mem, ypc, runY, hosts⟩ := path.steps a rfl
    have back : At P y.pc [.const ctl 1, .jmpPos ctl v.pc] := by rw [ypc, pc]; exact atBack
    let z := transfer ctl v.pc y
    have zmem : z.mem = d.update ctl 1 := by rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
    have zpc : z.pc = v.pc := transfer_pc ..
    have later := ih (Nat.le_of_succ_le hk) z (zmem.symm ▸ stable k d next) rfl (zpc.symm ▸ codeAt)
    have tail := (Records.back (runY rfl) back).append (run_transfer P ctl v.pc y (runY rfl) back) later
    have runBody : run P (f ⟨k,hk⟩).length a = PMF.pure y := by
      rw [len]
      exact (hosts P rfl pos _ le_rfl).run
    exact (Records.test running head).append (test_run running head) (middle.append runBody tail)

#print axioms Recorded.block_ops
#print axioms Recorded.countdown

end CVPRelease.DenomRAM
