import ExactCVP.ReleasePublicCopyCode

/-!
# Limits on reads along the same execution as the write certificate

The extra predicate tracks the actual source of each indirect load and every
operand, including loaded data and the word supplied to a store. The library
trace provides the write prefix, frame, placement law and machine charges.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)

/-- The input pointer, the five scratch words and the compiler control word. -/
def Register (r : ℕ) : Prop := r ≤ 4 ∨ r = 204 ∨ r = 256

/-- Only this small set of direct operands can be read. All effective load
addresses are inside the inclusive source interval. -/
def ReadOK (p L : ℕ) (m : Memory) : Instr → Prop
  | .add _ a b | .sub _ a b | .mul _ a b | .ediv _ a b | .emod _ a b
  | .store a b => Register a ∧ Register b
  | .load _ a => Register a ∧ p ≤ (m a).toNat ∧ (m a).toNat ≤ p+L
  | .jmpPos a _ => Register a
  | .const _ _ | .halt | .randBit _ => True

def Allowed (w : Window) (p L : ℕ) (m : Memory) (op : Instr) : Prop :=
  ReadOK p L m op ∧ ∀ z ∈ operands m op, bits z ≤ (w.env 0).width

/-- In particular there is no uniform word-size premise on unexamined memory. -/
structure Path (w : Window) (p L : ℕ) (E : Finset ℕ) (t : Text) (m u : Memory) (k : ℕ) : Prop
    extends Trace w E t m u k where
  access : ∀ (H : Program) (s : State), s.mem = m → s.halted = false →
    At H s.pc (fragment ctl (lowered t) s.pc) → AtSteps H k s (Allowed w p L)

variable {w : Window} {p L i j k : ℕ} {E F : Finset ℕ} {a b : Text} {m u v : Memory}
  {H : Program} {s z : State} {r : Fin 256} {target : ℕ}

theorem access_one {op : Instr} (fetch : H[s.pc]? = some op)
    (ok : Allowed w p L s.mem op) : AtSteps H 1 s (Allowed w p L) := by
  intro n hn x hx _ o ho
  obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
  obtain rfl : x = s := (PMF.mem_support_pure_iff ..).mp hx
  obtain rfl : o = op := Option.some.inj (ho.symm.trans fetch)
  exact ok

theorem access_join (path : run H i s = PMF.pure z) (f : AtSteps H i s (Allowed w p L))
    (g : AtSteps H j z (Allowed w p L)) : AtSteps H (i+j) s (Allowed w p L) := by
  intro n hn x hx
  by_cases h : n < i
  · exact f n h x hx
  · rw [show n = i+(n-i) by omega, run_add, path, PMF.pure_bind] at hx
    exact g (n-i) (by omega) x hx

theorem access_jump (fetch : H[s.pc]? = some (.jmpPos i target)) (reg : Register i)
    (word : bits (s.mem i) ≤ (w.env 0).width) : AtSteps H 1 s (Allowed w p L) :=
  access_one fetch ⟨reg, by simpa [operands] using word⟩

theorem access_edge (live : s.halted = false)
    (placed : At H s.pc [.const ctl 1, .jmpPos ctl target]) :
    AtSteps H 2 s (Allowed w p L) := by
  have head : H[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have next : H[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using placed 1 (by simp)
  exact access_join ((run_one H s).trans (step_const H s ctl 1 live head))
    (access_one head ⟨trivial, by simpa [operands] using Writer.word_one w⟩)
    (access_jump next (.inr (.inr rfl)) (by
      change bits ((s.mem.update ctl 1) ctl) ≤ _
      simp [Writer.word_one]))

/-- Local verification of the concrete instructions at their successive memories. -/
def Checked (w : Window) (p L : ℕ) (E : Finset ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: os, m =>
    (∀ d, op.lower bank 0 ≠ .fairBit d) ∧ safeOp w m (op.lower bank 0) ∧
    (op.lower bank 0).writeAddress m ∈ E ∧ ReadOK p L m (op.lower bank 0).instruction ∧
    Checked w p L E os ((op.lower bank 0).eval m false)

namespace Path

theorem enlarge (h : Path w p L E a m u i) (sub : E ⊆ F) : Path w p L F a m u i :=
  ⟨h.toTrace.mono sub, h.access⟩

theorem join (f : Path w p L E a m u i) (g : Path w p L E b u v j) :
    Path w p L E (.seq a b) m v (i+j) := by
  refine ⟨f.toTrace.seq g.toTrace, ?_⟩
  intro H s hm live placed
  obtain ⟨z, hz, pc, running, span⟩ := f.steps s hm
  exact access_join (span H live placed.first _ le_rfl).run (f.access H s hm live placed.first)
    (g.access H z hz (running live) (pc ▸ placed.second))

theorem atom (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w m (op.lower bank 0)) (dest : (op.lower bank 0).writeAddress m ∈ E)
    (ok : ReadOK p L m (op.lower bank 0).instruction) :
    Path w p L E (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  refine ⟨Build.Trace.atom op det safe dest, ?_⟩
  rintro H s rfl _ placed
  have head : H[s.pc]? = some (op.lower bank 0).instruction := by
    simpa [fragment, locations, Event.instruction, Named.Stmt.lower] using
      placed 0 (by simp [fragment, locations, Named.Stmt.lower])
  exact access_one head ⟨ok, safe.2⟩

theorem ofBlock (ops : Ops) (safe : Checked w p L E ops m) :
    Path w p L E (block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil =>
    refine ⟨Build.Trace.skip .., ?_⟩
    intro _ _ _ _ _ n hn
    exact (Nat.not_lt_zero _ hn).elim
  | cons o os ih =>
    obtain ⟨det, ok, dst, rd, rest⟩ := safe
    simpa only [block, evalBlock, List.length_cons, Nat.add_comm 1] using
      (atom o det ok dst rd).join (ih rest)

theorem taken (on : 0 < m r.val) (room : ctl < w.hi) (reg : Register r.val)
    (word : bits (m r.val) ≤ (w.env 0).width) (body : Path w p L E a m u k) :
    Path w p L E (.ifPos r a .skip) m u (1+k) := by
  refine ⟨Build.Trace.ifPos on room word body.toTrace, ?_⟩
  intro H s hm live placed
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+(lowered .skip).size+3) s
  have pc : x.pc = s.pc+(lowered .skip).size+3 := by simp [x, testState_pc, hm, on]
  exact access_join (test_run live head) (access_jump head reg (hm.symm ▸ word))
    (body.access H x hm rfl (pc ▸ branch))

theorem skipped (off : ¬0 < m r.val) (room : ctl < w.hi) (reg : Register r.val)
    (word : bits (m r.val) ≤ (w.env 0).width) (ctrl : ctl ∈ E) :
    Path w p L E (.ifPos r a .skip) m (m.update ctl 1) 3 := by
  refine ⟨Build.Trace.ifNonpos off room word ctrl (Build.Trace.skip ..), ?_⟩
  intro H s hm live placed
  obtain ⟨head, _, back, _⟩ := Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+(lowered .skip).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  exact access_join (test_run live head) (access_jump head reg (hm.symm ▸ word))
    (access_edge (s := x) rfl (by rw [pc]; exact back))

theorem done (off : ¬0 < m r.val) (room : ctl < w.hi) (reg : Register r.val)
    (word : bits (m r.val) ≤ (w.env 0).width) (ctrl : ctl ∈ E) :
    Path w p L E (.whilePos r a) m (m.update ctl 1) 3 := by
  refine ⟨Writer.loop_done room ctrl off word, ?_⟩
  intro H s hm live placed
  obtain ⟨head, leave, _, _⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  exact access_join (test_run live head) (access_jump head reg (hm.symm ▸ word))
    (access_edge (s := x) rfl (by rw [pc]; exact leave))

theorem more (on : 0 < m r.val) (room : ctl < w.hi) (reg : Register r.val)
    (word : bits (m r.val) ≤ (w.env 0).width) (ctrl : ctl ∈ E)
    (body : Path w p L E a m u i) (rest : Path w p L E (.whilePos r a) (u.update ctl 1) v j) :
    Path w p L E (.whilePos r a) m v (1+i+2+j) := by
  refine ⟨Writer.loop_more room ctrl on word body.toTrace rest.toTrace, ?_⟩
  intro H s hm live placed
  obtain ⟨head, _, branch, edge⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, testState_pc, hm, on]
  obtain ⟨y, hy, py, ly, span⟩ := body.steps x hm
  have here : At H x.pc (fragment ctl (lowered a) x.pc) := pc ▸ branch
  have back : At H y.pc [.const ctl 1, .jmpPos ctl s.pc] := by rw [py, pc]; exact edge
  let z := transfer ctl s.pc y
  have loop : At H z.pc (fragment ctl (lowered (.whilePos r a)) z.pc) := by
    rw [show z.pc = s.pc from transfer_pc ..]
    exact placed
  simpa only [Nat.add_assoc] using
    access_join (test_run live head) (access_jump head reg (hm.symm ▸ word))
      (access_join (span H rfl here _ le_rfl).run (body.access H x hm rfl here)
        (access_join (run_transfer H ctl s.pc y (ly rfl) back)
          (access_edge (ly rfl) back) (rest.access H z (by simp [z, hy]) rfl loop)))

end Path
end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.Path.ofBlock
#print axioms CVPRelease.PublicCopy.Path.more
#print axioms CVPRelease.PublicCopy.Path.skipped
