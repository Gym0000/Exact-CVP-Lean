import ExactCVP.Base

/-! Exact load observations alongside charged executions. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

abbrev Reads := List (ℕ × ℤ)

/-- Record the effective address and contents of an indirect load before it executes. -/
def observe (m : Memory) : Instr → Reads
  | .load _ a => [((m a).toNat, m (m a).toNat)]
  | _ => []

/-- Each tick witnesses an actual fetch and one step of the placed RAM program.
The list includes every load in order. The write restriction applies at each tick. -/
inductive Executed (P : Program) (E : Finset ℕ) : State → ℕ → Reads → Prop
  | done (s : State) : Executed P E s 0 []
  | tick {s u : State} {i : Instr} {k : ℕ} {xs : Reads}
      (live : s.halted = false) (fetch : P[s.pc]? = some i)
      (step : run P 1 s = PMF.pure u)
      (write : ∀ a, writeTarget s.mem i = some a → a ∈ E)
      (tail : Executed P E u k xs) :
      Executed P E s (k+1) (observe s.mem i ++ xs)

namespace Executed

variable {P : Program} {E : Finset ℕ} {s u : State} {k j : ℕ} {xs ys : Reads}

theorem append (f : Executed P E s k xs) (path : run P k s = PMF.pure u)
    (g : Executed P E u j ys) : Executed P E s (k+j) (xs ++ ys) := by
  induction f with
  | done s =>
    have eq : u = s := (PMF.mem_support_pure_iff _ _).mp
      (show u ∈ (run P 0 s).support from by rw [path]; simp)
    subst u
    simpa using g
  | @tick s v i k xs live fetch one write tail ih =>
    rw [Nat.add_comm k 1, run_add, one, PMF.pure_bind] at path
    rw [Nat.succ_add, List.append_assoc]
    exact .tick live fetch one write (ih path)

theorem writes (f : Executed P E s k xs) : WritePrefix P s k E := by
  induction f with
  | done =>
    intro j hj
    omega
  | @tick s v i k xs live fetch one write tail ih =>
    rw [Nat.add_comm k 1]
    apply writePrefix_append one _ ih
    intro j hj u hu _ op code a hit
    obtain rfl : j = 0 := by omega
    have eq : u = s := (PMF.mem_support_pure_iff _ _).mp hu
    subst u
    obtain rfl : op = i := Option.some.inj (code.symm.trans fetch)
    exact write a hit

theorem jump {r target : ℕ} (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos r target)) :
    Executed P E s 1 [] :=
  .tick live fetch (test_run live fetch) (by intro a h; cases h) (.done _)

theorem back {target : ℕ} (live : s.halted = false)
    (placed : At P s.pc [.const ctl 1, .jmpPos ctl target]) (ctrl : ctl ∈ E) :
    Executed P E s 2 [] := by
  have a : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have b : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc + 1]? = _
    simpa using placed 1 (by simp)
  have one : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const P s ctl 1 live a]
  exact .tick live a one (fun _ h => (Option.some.inj h) ▸ ctrl) (jump rfl b)

end Executed

/-- A charged returning path and its exact load trace at every placement. -/
structure Path (w : Window) (E : Finset ℕ) (code : Text) (m u : Memory)
    (k : ℕ) (xs : Reads) : Prop where
  steps : Steps w code m u k
  trace : ∀ P s, s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered code) s.pc) → Executed P E s k xs

namespace Path

variable {w : Window} {E : Finset ℕ} {a b : Text} {m u v : Memory} {k j : ℕ}
    {xs ys : Reads} {r : Fin 256}

theorem prefixIn (f : Path w E a m u k xs) : PrefixIn a m k E :=
  fun P s hm live placed => (f.trace P s hm live placed).writes

theorem frame (f : Path w E a m u k xs) : SameOutside E m u := by
  let s : State := ⟨0, m, false, 0, 0⟩
  let P := fragment ctl (lowered a) 0
  have placed : At P s.pc (fragment ctl (lowered a) s.pc) := At.self _
  obtain ⟨z, hz, _, _, span⟩ := f.steps s rfl
  have ret := (span P rfl placed _ le_rfl).run
  have kept := (f.prefixIn P s rfl rfl placed).frame k le_rfl z (by rw [ret]; simp)
  rwa [hz] at kept

theorem runs {post : Memory → Prop} (f : Path w E a m u k xs)
    (bound : k ≤ j) (value : post u) : Runs w a m j E post :=
  ⟨u, k, f.steps, bound, value, f.frame, f.prefixIn⟩

theorem seq (f : Path w E a m u k xs) (g : Path w E b u v j ys) :
    Path w E (.seq a b) m v (k+j) (xs ++ ys) := by
  refine ⟨f.steps.seq g.steps, ?_⟩
  intro P s hm live placed
  obtain ⟨z, hz, pc, ok, span⟩ := f.steps s hm
  exact (f.trace P s hm live placed.first).append (span P live placed.first _ le_rfl).run
    (g.trace P z hz (ok live) (pc ▸ placed.second))

noncomputable def observations : Ops → Memory → Reads
  | [], _ => []
  | op :: rest, m => observe m (op.lower bank 0).instruction ++
      observations rest ((op.lower bank 0).eval m false)

theorem block (ops : Ops) (safe : safeBlock w ops m) (writes : writesIn E ops m) :
    Path w E (LinftySVP.Layered.block ops) m (evalBlock ops m) ops.length
      (observations ops m) := by
  induction ops generalizing m with
  | nil => exact ⟨Steps.skip w m, fun _ s _ _ _ => .done s⟩
  | cons op rest ih =>
    let o := op.lower bank 0
    have first : Path w E (.atom op) m (o.eval m false) 1 (observe m o.instruction) := by
      refine ⟨Steps.atom op safe.1 safe.2.1, ?_⟩
      rintro P s rfl live placed
      have fetch : P[s.pc]? = some o.instruction := by
        simpa [fragment, locations, Event.instruction, Named.Stmt.lower, o] using
          placed 0 (by simp [fragment, locations, Named.Stmt.lower])
      have target (x : Op) : writeTarget s.mem x.instruction = some (x.writeAddress s.mem) := by
        cases x <;> rfl
      have written : ∀ d, writeTarget s.mem o.instruction = some d → d ∈ E := by
        rw [target]
        exact fun _ h => (Option.some.inj h) ▸ writes.1
      have path := (Deterministic.atom ctl o safe.1).correct P s live placed
      simpa only [List.append_nil] using Executed.tick live fetch path written (.done _)
    simpa only [LinftySVP.Layered.block, evalBlock, List.length_cons, Nat.add_comm 1,
      observations] using first.seq (ih safe.2.2 writes.2)

end Path
end CVPRelease.Ticket
