import ExactCVP.ReleaseBranchRun

/-!
# Safety of the fetched arithmetic instructions

The model gives division by zero a total meaning. The following stronger
property refers to the actual divisor at every executed division. It also
distinguishes the signed test register from the two natural predecessors.
-/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

/-- Permitted direct addresses, including both inputs and compiler control. -/
def readable (a : ℕ) : Bool :=
  (20 ≤ a && a < 60) || a == 200 || a == 201 || a == 256

/-- Check the register operands of a physical instruction, independently
of the numerical targets of its jumps. Reject every indirect opcode. -/
def direct : Instr → Bool
  | .const d _ | .jmpPos d _ => readable d
  | .add d a b | .sub d a b | .mul d a b | .ediv d a b =>
    readable d && readable a && readable b
  | _ => false

/-- Static footprint of all 68 physical instructions at every base PC. -/
theorem direct_fragment (pc : ℕ) :
    (fragment ctl (lowered branchText) pc).all direct = true := by rfl

theorem direct_range {i : Instr} (ok : direct i = true)
    (m : Memory) {a : ℕ} (read : a ∈ memoryAddresses m i) :
    (20 ≤ a ∧ a < 60) ∨ a = 200 ∨ a = 201 ∨ a = 256 := by
  have h : readable a = true := by
    cases i <;> simp [direct, memoryAddresses] at ok read <;> grind
  simpa [readable, or_assoc] using h

theorem address_range {i : Instr} {pc : ℕ} (inside : i ∈ fragment ctl (lowered branchText) pc)
    (m : Memory) {a : ℕ} (read : a ∈ memoryAddresses m i) :
    (20 ≤ a ∧ a < 60) ∨ a = 200 ∨ a = 201 ∨ a = 256 :=
  direct_range (List.all_eq_true.mp (direct_fragment pc) i inside) m read

/-- Only register 50 is a signed comparison difference. -/
def arithmeticOK (m : Memory) : Instr → Prop
  | .ediv _ a b => 0 ≤ m a ∧ 0 < m b
  | .sub d a b => d = 50 ∨ m b ≤ m a
  | _ => True

/-- Every opcode actually fetched within this prefix is direct and safe. -/
def ArithmeticPrefix (P : Program) (s : State) (k : ℕ) : Prop :=
  ∀ j < k, ∀ u ∈ (run P j s).support, u.halted = false →
    ∀ i, P[u.pc]? = some i → direct i = true ∧ arithmeticOK u.mem i

theorem ArithmeticPrefix.access {P : Program} {s : State} {k : ℕ}
    (h : ArithmeticPrefix P s k) {j : ℕ} (hj : j < k) {u : State}
    (hu : u ∈ (run P j s).support) (live : u.halted = false) {i : Instr}
    (fetch : P[u.pc]? = some i) {a : ℕ} (used : a ∈ memoryAddresses u.mem i) :
    (20 ≤ a ∧ a < 60) ∨ a = 200 ∨ a = 201 ∨ a = 256 :=
  direct_range (h j hj u hu live i fetch).1 u.mem used

theorem ArithmeticPrefix.divisor {P : Program} {s : State} {k : ℕ}
    (h : ArithmeticPrefix P s k) {j : ℕ} (hj : j < k) {u : State}
    (hu : u ∈ (run P j s).support) (live : u.halted = false) {d a b : ℕ}
    (fetch : P[u.pc]? = some (.ediv d a b)) : 0 ≤ u.mem a ∧ 0 < u.mem b :=
  (h j hj u hu live _ fetch).2

variable {P : Program} {s x z : State} {k j : ℕ}

/-- A path with arithmetic safety on its entire prefix. -/
structure Path (P : Program) (s z : State) (k : ℕ) : Prop where
  run_eq : run P k s = PMF.pure z
  valid : ArithmeticPrefix P s k

theorem Path.join (a : Path P s x k) (b : Path P x z j) : Path P s z (k+j) := by
  refine ⟨by rw [run_add, a.run_eq, PMF.pure_bind, b.run_eq], ?_⟩
  intro l hl u hu live i fetch
  by_cases early : l < k
  · exact a.valid l early u hu live i fetch
  · rw [show l = k + (l-k) by omega, run_add, a.run_eq, PMF.pure_bind] at hu
    exact b.valid (l-k) (by omega) u hu live i fetch

theorem Path.one {i : Instr} (fetch : P[s.pc]? = some i) (ok : direct i = true ∧ arithmeticOK s.mem i)
    (step : run P 1 s = PMF.pure z) : Path P s z 1 := by
  refine ⟨step, ?_⟩
  intro j hj u hu _ o ho
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  exact (Option.some.inj (fetch.symm.trans ho)) ▸ ok

theorem Path.test {a target : ℕ} (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos a target)) (addr : readable a = true) :
    Path P s (testState a target s) 1 :=
  one fetch ⟨addr, trivial⟩ (test_run live fetch)

theorem Path.edge {target : ℕ} (live : s.halted = false)
    (placed : At P s.pc [.const ctl 1, .jmpPos ctl target]) :
    Path P s (transfer ctl target s) 2 := by
  have start : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have stop : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using placed 1 (by simp)
  exact (one start ⟨rfl, trivial⟩ ((run_one P s).trans (step_const _ _ _ _ live start))).join
    (test rfl stop rfl)

/-- Auxiliary path statement used alongside the priced `Steps` proof. -/
def Checked (t : Text) (m u : Memory) (k : ℕ) : Prop :=
  ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered t) s.pc) →
    ∃ z, z.mem = u ∧ z.pc = s.pc + (lowered t).size ∧ z.halted = false ∧ Path P s z k

variable {m u v : Memory} {a b : Text} {r : Fin 256}

theorem Checked.skip (m : Memory) : Checked .skip m m 0 := by
  intro P s hs live _
  exact ⟨s, hs, rfl, live, rfl, by intro j hj; omega⟩

theorem Checked.atom (o : Named.Op (Fin 256)) (det : ∀ d, o.lower bank 0 ≠ .fairBit d)
    (ok : direct (o.lower bank 0).instruction = true ∧ arithmeticOK m (o.lower bank 0).instruction) :
    Checked (.atom o) m ((o.lower bank 0).eval m false) 1 := by
  rintro P s rfl live placed
  let f := Deterministic.atom ctl (o.lower bank 0) det
  have fetch : P[s.pc]? = some (o.lower bank 0).instruction := by
    simpa [fragment, locations, Named.Stmt.lower, Event.instruction] using
      placed 0 (by simp [fragment, locations, Named.Stmt.lower])
  exact ⟨f.result s, Deterministic.atom_memory .., f.result_pc s, f.result_running s live,
    Path.one fetch ok (f.correct P s live placed)⟩

theorem Checked.seq (h : Checked a m u k) (g : Checked b u v j) :
    Checked (.seq a b) m v (k+j) := by
  intro P s hs live placed
  obtain ⟨x, hx, pc, lx, f⟩ := h P s hs live placed.first
  obtain ⟨z, hz, pz, lz, t⟩ := g P x hx lx (pc ▸ placed.second)
  exact ⟨z, hz, by rw [pz, pc]; exact Nat.add_assoc .., lz, f.join t⟩

def okBlock : Ops → Memory → Prop
  | [], _ => True
  | o :: os, m => (∀ d, o.lower bank 0 ≠ .fairBit d) ∧
    (direct (o.lower bank 0).instruction = true ∧ arithmeticOK m (o.lower bank 0).instruction) ∧
    okBlock os ((o.lower bank 0).eval m false)

theorem Checked.block (os : Ops) (ok : okBlock os m) :
    Checked (block os) m (evalBlock os m) os.length := by
  induction os generalizing m with
  | nil => exact skip m
  | cons o os ih =>
    simpa only [LinftySVP.Layered.block, evalBlock, List.length_cons, Nat.add_comm 1] using
      (atom o ok.1 ok.2.1).seq (ih ok.2.2)

theorem Checked.yes (addr : readable r.val = true) (on : 0 < m r.val) (h : Checked a m u k) :
    Checked (.ifPos r a b) m u (1+k) := by
  intro P s hs live placed
  simp only [lowered, Named.Stmt.lower, bank_address_zero] at placed
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts placed
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+(lowered b).size+3 := by simp [x, testState_pc, hs, on]
  obtain ⟨z, hz, pz, lz, trace⟩ := h P x hs rfl (pc ▸ branch)
  refine ⟨z, hz, ?_, lz, (Path.test live head addr).join trace⟩
  rw [pz, pc]
  change _ = s.pc + ((lowered a).size + (lowered b).size + 3)
  omega

theorem Checked.no (addr : readable r.val = true) (off : ¬0 < m r.val) (h : Checked b m u k) :
    Checked (.ifPos r a b) m (u.update 256 1) (1+k+2) := by
  intro P s hs live placed
  simp only [lowered, Named.Stmt.lower, bank_address_zero] at placed
  obtain ⟨head, branch, back, _⟩ := Returning.if_parts placed
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hs, off]
  obtain ⟨y, hy, py, ly, trace⟩ := h P x hs rfl (pc ▸ branch)
  let target := s.pc+(lowered b).size+3+(lowered a).size
  have code : At P y.pc [.const ctl 1, .jmpPos ctl target] := by
    rw [py, pc]; exact back
  refine ⟨transfer ctl target y, by rw [transfer_mem, hy]; rfl, ?_, rfl,
    ((Path.test live head addr).join trace).join (Path.edge ly code)⟩
  rw [transfer_pc]
  change target = s.pc + ((lowered a).size + (lowered b).size + 3)
  unfold target
  omega

theorem Checked.done (addr : readable r.val = true) (off : ¬0 < m r.val) :
    Checked (.whilePos r a) m (m.update 256 1) 3 := by
  intro P s hs live placed
  simp only [lowered, Named.Stmt.lower, bank_address_zero] at placed
  obtain ⟨head, exitAt, _, _⟩ := placed.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x, testState_pc, hs, off]
  have code : At P x.pc [.const ctl 1, .jmpPos ctl (s.pc+(lowered a).size+5)] :=
    pc.symm ▸ exitAt
  refine ⟨_, ?_, ?_, rfl, (Path.test live head addr).join (Path.edge (s := x) rfl code)⟩
  · rw [transfer_mem]
    change s.mem.update 256 1 = _
    rw [hs]
  · rw [transfer_pc]
    exact Nat.add_assoc ..

theorem Checked.more (addr : readable r.val = true) (on : 0 < m r.val) (h : Checked a m u k)
    (tail : Checked (.whilePos r a) (u.update 256 1) v j) :
    Checked (.whilePos r a) m v (1+k+2+j) := by
  intro P s hs live placed
  simp only [lowered, Named.Stmt.lower, bank_address_zero] at placed
  obtain ⟨head, _, body, back⟩ := placed.whileParts
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x, testState_pc, hs, on]
  obtain ⟨y, hy, py, ly, trace⟩ := h P x hs rfl (pc ▸ body)
  have code : At P y.pc [.const ctl 1, .jmpPos ctl s.pc] := by rw [py, pc]; exact back
  let t := transfer ctl s.pc y
  have pt : t.pc = s.pc := transfer_pc ..
  have ht : t.mem = u.update 256 1 := by rw [transfer_mem, hy]; rfl
  obtain ⟨z, hz, pz, lz, tr⟩ := tail P t ht rfl (by
    rw [pt]
    simpa only [lowered, Named.Stmt.lower, bank_address_zero] using placed)
  exact ⟨z, hz, by rw [pz, pt], lz,
    (((Path.test live head addr).join trace).join (Path.edge ly code)).join tr⟩

private theorem return_le (h : run P k s = PMF.pure x) (lx : x.halted = false)
    (stop : P[x.pc]? = some .halt) (g : run P j s = PMF.pure z)
    (lz : z.halted = false) : j ≤ k := by
  by_contra bad
  have eq : PMF.pure z = PMF.pure (x.advance 1 x.pc x.mem true) := by
    rw [← g, show j = k + (1 + (j-k-1)) by omega, run_add, h, PMF.pure_bind,
      run_add, run_one, step_halt _ _ lx stop, PMF.pure_bind, run_halted _ _ _ rfl]
  have same : z = x.advance 1 x.pc x.mem true := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [← eq]
    simp
  rw [same] at lz
  contradiction

/-- Identify the arithmetic proof's run with the charged run. For the
uniqueness argument alone, use a caller with a halt immediately after the
fragment. Both paths must return live at the same step. -/
theorem Checked.agrees {W : Window} (h : Checked a m u k) (g : Steps W a m v j) :
    k = j ∧ u = v := by
  let start : State := ⟨0,m,false,0,0⟩
  let code := fragment ctl (lowered a) 0
  let prog := code ++ [.halt]
  have place : At prog 0 code := (At.self prog).left
  have stop : prog[(lowered a).size]? = some .halt := by
    rw [show (lowered a).size = code.length from (fragment_length ..).symm]
    simp [prog]
  obtain ⟨f, fm, fp, fl, path⟩ := h prog start rfl rfl place
  obtain ⟨b, bm, bp, bl, span⟩ := g start rfl
  have runB := (span prog rfl place _ le_rfl).run
  have eq : k = j := Nat.le_antisymm
    (return_le runB (bl rfl) (by simpa [bp, start] using stop) path.run_eq fl)
    (return_le path.run_eq fl (by simpa [fp, start] using stop) runB (bl rfl))
  subst j
  have same : f = b := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [← runB, path.run_eq]
    simp
  exact ⟨rfl, fm.symm.trans (same ▸ bm)⟩

/-- Recover the postcondition, the exact priced execution, the frame,
and the write prefix on the arithmetic proof's very same clock. -/
theorem Checked.certify {W : Window} {E : Finset ℕ} {post : Memory → Prop}
    (h : Checked a m u k) (g : Runs W a m j E post) :
    Steps W a m u k ∧ k ≤ j ∧ post u ∧ SameOutside E m u ∧ PrefixIn a m k E := by
  obtain ⟨v, l, path, budget, value, frame, pre⟩ := g
  obtain ⟨rfl, rfl⟩ := h.agrees path
  exact ⟨path, budget, value, frame, pre⟩

#print axioms Checked.certify

end CVPRelease.Branch
