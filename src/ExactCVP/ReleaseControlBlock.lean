import ExactCVP.ReleaseControlLayout

/-!
# Exact ticks and charges from straight-line library certificates

A library run supplies an upper bound on the number of instructions.
For a block of deterministic leaves, the PC after any prefix identifies
the exact number of instructions taken. This recovers the precise charge
of the block even when the library's window bound would be too large.
-/

namespace CVPRelease.Control

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {H : Program} {s t : State} {w : Window} {k : ℕ} {ops : Ops}

theorem block_width (ops : Ops) : (lowered (block ops)).size = ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change 1 + (lowered (block ops)).size = ops.length + 1
    rw [ih, Nat.add_comm]

/-- Placement and safety only concern the block. No restriction is needed
on what the caller will do at the first address beyond the block. -/
theorem block_prefix_pc (safe : safeBlock w ops s.mem) (live : s.halted = false)
    (placed : At H s.pc (fragment ctl (lowered (block ops)) s.pc))
    (hk : k ≤ ops.length) (path : run H k s = PMF.pure t) :
    t.pc = s.pc + k := by
  induction k generalizing ops s with
  | zero =>
    have ht : t ∈ (run H 0 s).support := by rw [path, PMF.mem_support_pure_iff]
    obtain rfl : t = s := (PMF.mem_support_pure_iff _ _).mp ht
    rfl
  | succ k ih =>
    cases ops with
    | nil => simp at hk
    | cons op ops =>
      let o := op.lower bank 0
      let u := s.advance (instructionCost s.mem o.instruction) (s.pc + 1)
        (o.eval s.mem false) false
      have found : H[s.pc]? = some o.instruction := placed.first 0 (by change 0 < 1; decide)
      have first : step H s = PMF.pure u := Address.op_step o live found safe.1
      rw [Nat.add_comm k 1, run_add, run_one, first, PMF.pure_bind] at path
      have pc := ih (s := u) safe.2.2 rfl placed.second (Nat.le_of_succ_le_succ hk) path
      change t.pc = s.pc + 1 + k at pc
      omega

/-- Execute a certified block in the given physical program. The existential
tick count of `Runs` must be its static length. The time equality uses the
machine costs in each successive pre-instruction memory. -/
theorem block_exec {E : Finset ℕ} {post : Memory → Prop}
    (cert : Runs w (block ops) s.mem ops.length E post)
    (safe : safeBlock w ops s.mem) (live : s.halted = false)
    (placed : At H s.pc (fragment ctl (lowered (block ops)) s.pc)) :
    ∃ t : State, run H ops.length s = PMF.pure t ∧
      t.pc = s.pc + ops.length ∧ t.halted = false ∧ post t.mem ∧
      t.time = s.time + Address.blockCharge ops s.mem ∧ SameOutside E s.mem t.mem ∧
      PrefixIn (block ops) s.mem ops.length E := by
  obtain ⟨u, j, steps, hj, value, fr, pre⟩ := cert
  obtain ⟨t, mt, pt, lt, trace⟩ := steps s rfl
  have path := (trace H live placed _ le_rfl).run
  rw [block_width] at pt
  have eq : j = ops.length :=
    Nat.add_left_cancel ((block_prefix_pc safe live placed hj path).symm.trans pt)
  subst j
  exact ⟨t, path, pt, lt live, mt.symm ▸ value, Address.block_time ops safe live placed path,
    mt.symm ▸ fr, pre⟩

end CVPRelease.Control
