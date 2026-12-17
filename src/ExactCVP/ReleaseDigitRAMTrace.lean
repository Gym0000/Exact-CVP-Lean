import ExactCVP.ReleaseDigitRAMPlaced

/-!
# Operand and result widths on the actual execution

The machine's standard instruction bounds are asymmetric. In particular
a multiplication requires bounds on its inputs. Here we also account for
the entire product, the payload of every store, and both kinds of jump.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (State Instr Program Memory bits run run_add run_one
  deterministicState constState step_const)
open LinftySVP.Algorithm.Structured (At Deterministic fragment locations Event Op)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget step_outside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose

/-- Every supported state has a fetched, deterministic instruction, with
bounded actual operands and bounded contents at its actual write target. -/
def WordTrace (P : Program) (s : State) (k d : ℕ) : Prop :=
  ∀ j < k, ∀ v ∈ (run P j s).support, v.halted = false ∧
    ∃ op, P[v.pc]? = some op ∧ run P 1 v = PMF.pure (deterministicState v op) ∧
      (∀ z ∈ operands v.mem op, bits z ≤ d) ∧
      ∀ x, writeTarget v.mem op = some x → bits ((deterministicState v op).mem x) ≤ d

/-- Quantify the trace over every code address and enclosing program. -/
def WordSafe (t : Text) (m : Memory) (k d : ℕ) : Prop :=
  ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) → WordTrace P s k d

/-- Local checks on the real lowered instructions, before and after evaluation. -/
def BlockWords (d : ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: rest, m =>
    let o := op.lower bank 0
    (∀ x, o ≠ .fairBit x) ∧ (∀ z ∈ operands m o.instruction, bits z ≤ d) ∧
    bits (o.eval m false (o.writeAddress m)) ≤ d ∧ BlockWords d rest (o.eval m false)

variable {P : Program} {s u : State} {k l d : ℕ} {m y : Memory} {W : Window}
  {t b : Text} {r target : ℕ}

theorem WordTrace.append (a : WordTrace P s k d) (path : run P k s = PMF.pure u)
    (b : WordTrace P u l d) : WordTrace P s (k+l) d := by
  intro j hj v hv
  by_cases h : j < k
  · exact a j h v hv
  · rw [← Nat.add_sub_of_le (le_of_not_gt h), run_add, path, PMF.pure_bind] at hv
    exact b (j-k) (by omega) v hv

theorem WordTrace.single (op : Instr) (live : s.halted = false) (fetch : P[s.pc]? = some op)
    (det : run P 1 s = PMF.pure (deterministicState s op))
    (reads : ∀ z ∈ operands s.mem op, bits z ≤ d)
    (write : ∀ x, writeTarget s.mem op = some x → bits ((deterministicState s op).mem x) ≤ d) :
    WordTrace P s 1 d := by
  intro j hj v hv
  obtain rfl := Nat.lt_one_iff.mp hj
  obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  exact ⟨live, op, fetch, det, reads, write⟩

theorem WordTrace.jump (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos r target)) (small : bits (s.mem r) ≤ d) :
    WordTrace P s 1 d :=
  single _ live fetch (test_run live fetch) (by simpa [operands] using small)
    (by simp [writeTarget])

theorem WordTrace.transfer (live : s.halted = false)
    (code : At P s.pc [.const ctl 1, .jmpPos ctl target]) (hd : 1 ≤ d) :
    WordTrace P s 2 d := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using code 0 (by simp)
  have next : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc+1]? = _
    simpa using code 1 (by simp)
  have step : run P 1 s = PMF.pure (constState s ctl 1) :=
    (run_one ..).trans (step_const _ _ _ _ live first)
  have written : bits ((constState s ctl 1).mem ctl) ≤ d := by
    change bits ((s.mem.update ctl 1) ctl) ≤ d
    simpa using hd
  refine append (single _ live first step (by simpa [operands] using hd) ?_) step
    (jump rfl next written)
  intro x hx
  obtain rfl : ctl = x := Option.some.inj hx
  exact written

private theorem atom_state (s : State) (o : Op) (clean : ∀ x, o ≠ .fairBit x) :
    (Deterministic.atom ctl o clean).result s = deterministicState s o.instruction := by
  cases o <;> first | rfl | exact (clean _ rfl).elim

private theorem atom_target (s : State) (o : Op) (clean : ∀ x, o ≠ .fairBit x)
    (small : bits (o.eval s.mem false (o.writeAddress s.mem)) ≤ d)
    (x : ℕ) (hx : writeTarget s.mem o.instruction = some x) :
    bits ((deterministicState s o.instruction).mem x) ≤ d := by
  rw [← atom_state s o clean]
  have addr : writeTarget s.mem o.instruction = some (o.writeAddress s.mem) := by
    cases o <;> rfl
  rw [← Option.some.inj (addr.symm.trans hx)]
  exact small

theorem WordSafe.ofBlock (ops : Ops) (h : BlockWords d ops m) :
    WordSafe (block ops) m ops.length d := by
  induction ops generalizing m with
  | nil => intro _ _ _ _ _ j hj; exact (Nat.not_lt_zero _ hj).elim
  | cons op rest ih =>
    rintro P s rfl live placed
    let o := op.lower bank 0
    let c := Deterministic.atom ctl o h.1
    have head : At P s.pc (fragment ctl (.atom o) s.pc) := placed.first
    have fetch : P[s.pc]? = some o.instruction := by
      simpa [fragment, locations, Event.instruction] using head 0 (by simp [fragment, locations])
    have first : run P 1 s = PMF.pure (c.result s) := c.correct P s live head
    have step : run P 1 s = PMF.pure (deterministicState s o.instruction) := by
      rw [← atom_state s o h.1]
      exact first
    have tail : At P (c.result s).pc (fragment ctl (lowered (block rest)) (c.result s).pc) :=
      placed.second
    rw [List.length_cons, Nat.add_comm]
    exact (WordTrace.single _ live fetch step h.2.1 (atom_target s o h.1 h.2.2.1)).append first
      (ih h.2.2.2 P _ rfl (c.result_running s live) tail)

theorem WordSafe.seq (first : WordSafe t m k d) (steps : Steps W t m y k)
    (rest : WordSafe b y l d) : WordSafe (.seq t b) m (k+l) d := by
  intro P s hm live code
  obtain ⟨v, mem, pc, running, runV⟩ := steps s hm
  exact (first P s hm live code.first).append (runV P live code.first _ le_rfl).run
    (rest P v mem (running live) (pc ▸ code.second))

/-- Old garbage may be arbitrarily large. Every cell that actually changes
at a supported prefix fits the stated data bound at that prefix. -/
theorem WordTrace.changed (h : WordTrace P s k d) (j : ℕ) (hj : j ≤ k)
    (v : State) (hv : v ∈ (run P j s).support) (x : ℕ) :
    v.mem x = s.mem x ∨ bits (v.mem x) ≤ d := by
  induction j generalizing v with
  | zero =>
    obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    exact .inl rfl
  | succ j ih =>
    rw [run_add] at hv
    obtain ⟨q, hq, hstep⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    obtain ⟨_, op, fetch, det, _, size⟩ := h j hj q hq
    by_cases hit : writeTarget q.mem op = some x
    · rw [det] at hstep
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hstep
      exact .inr (size x hit)
    · rw [run_one] at hstep
      have eq := step_outside P q v x (fun _ _ f => (Option.some.inj (fetch.symm.trans f)) ▸ hit)
        hstep
      rw [eq]
      exact ih (by omega) q hq

#print axioms WordSafe.ofBlock
#print axioms WordTrace.changed

end CVPRelease.DigitRAM
