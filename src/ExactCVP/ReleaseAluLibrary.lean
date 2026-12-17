import ExactCVP.ReleaseAluRun

/-!
# Transport between exact raw executions and library certificates

A returning text has a unique duration on a fixed memory. Place the text at
zero with no following instruction. A second execution that ran longer would
have halted at the end of the first one. This recovers the precise tick count
from the existential witness of `Runs`.
-/

namespace CVPRelease.Alu

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w w' : Window} {body : Text} {m u v : Memory} {k l : ℕ}

/-- Running past the returning PC of the fragment alone would halt immediately. -/
theorem steps_ticks_le (first : Steps w body m u k) (second : Steps w' body m v l) : l ≤ k := by
  by_contra! lt
  let code := fragment ctl (lowered body) 0
  obtain ⟨s, _, pc, live, path⟩ := first (init m) rfl
  obtain ⟨t, _, _, live', path'⟩ := second (init m) rfl
  have run₁ := (path code rfl (At.self code) _ le_rfl).run
  have run₂ := (path' code rfl (At.self code) _ le_rfl).run
  have endPC : s.pc = code.length := by
    rw [pc, fragment_length]
    exact Nat.zero_add _
  have past : code[s.pc]? = none := List.getElem?_eq_none endPC.ge
  let stopped : State := {s with halted := true}
  have stop : run code 1 s = PMF.pure stopped := by
    rw [run_one]
    simp only [step, FasterSVP.RAM.step, live rfl, Bool.false_eq_true, ↓reduceIte, past, stopped]
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ l from lt)
  rw [run_add, run_add, run₁, PMF.pure_bind, stop, PMF.pure_bind,
    run_halted code extra stopped rfl] at run₂
  have eq : t = stopped := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [run₂, PMF.mem_support_pure_iff]
  have ht := live' rfl
  rw [eq] at ht
  contradiction

theorem steps_ticks_eq (first : Steps w body m u k) (second : Steps w' body m v l) : k = l :=
  Nat.le_antisymm (steps_ticks_le second first) (steps_ticks_le first second)

theorem lowered_block_size (ops : Ops) : (lowered (block ops)).size = ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change 1 + (lowered (block ops)).size = ops.length + 1
    rw [ih, Nat.add_comm]

variable {ops : Ops} {charge : ℕ} {E : Finset ℕ} {post : Memory → Prop}

/-- Certify a straight-line fragment using its actual placed runs and write prefixes.
The window is selected from the instructions and operands of this execution. -/
theorem certify_block
    (det : ∀ op ∈ ops, ∀ r, op.lower bank 0 ≠ .fairBit r)
    (raw : ∀ (H : Program) (s : State), s.mem = m → s.halted = false →
      At H s.pc (fragment ctl (lowered (block ops)) s.pc) →
      ∃ t, Execution H s t ops.length charge E ∧ post t.mem) :
    ∃ w, safeBlock w ops m ∧ Address.blockCharge ops m = charge ∧
      Runs w (block ops) m ops.length E post := by
  obtain ⟨w, safe⟩ := Address.block_window ops m det
  have steps := Steps.block ops safe
  let code := fragment ctl (lowered (block ops)) 0
  obtain ⟨t, trace, out⟩ := raw code (init m) rfl rfl (At.self code)
  obtain ⟨z, mz, _, _, span⟩ := steps (init m) rfl
  have path := (span code rfl (At.self code) _ le_rfl).run
  have eq : t = z := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [← path, trace.path, PMF.mem_support_pure_iff]
  have mem : t.mem = evalBlock ops m := eq.symm ▸ mz
  have clock := Address.block_time ops (s := init m) safe rfl (At.self code) trace.path
  refine ⟨w, safe, Nat.add_left_cancel (clock.symm.trans trace.time), _, ops.length,
    steps, le_rfl, mem ▸ out, ?_, ?_⟩
  · rw [← mem]
    exact trace.outside
  · intro H s hm live placed
    obtain ⟨_, exec, _⟩ := raw H s hm live placed
    exact exec.writes

/-- Eliminate a library run at the caller's actual placement. The clock uses
the sum on pre-step memories, even for very differently sized inputs. -/
theorem run_certified {H : Program} {s : State}
    (safe : safeBlock w ops s.mem) (cost : Address.blockCharge ops s.mem = charge)
    (cert : Runs w (block ops) s.mem ops.length E post)
    (live : s.halted = false) (placed : At H s.pc (fragment ctl (lowered (block ops)) s.pc)) :
    ∃ t, Execution H s t ops.length charge E ∧ post t.mem ∧
      SameOutside E s.mem t.mem ∧ PrefixIn (block ops) s.mem ops.length E := by
  obtain ⟨u, j, steps, _, out, outside, pre⟩ := cert
  obtain rfl : j = ops.length := steps_ticks_eq steps (Steps.block ops safe)
  obtain ⟨t, mt, pc, lt, span⟩ := steps s rfl
  have path := (span H live placed _ le_rfl).run
  have clock := Address.block_time ops safe live placed path
  rw [cost] at clock
  rw [lowered_block_size] at pc
  refine ⟨t, ⟨path, pc, lt live, clock, pre H s rfl live placed⟩, ?_, ?_, pre⟩
  · rw [mt]
    exact out
  · rw [mt]
    exact outside

end CVPRelease.Alu
