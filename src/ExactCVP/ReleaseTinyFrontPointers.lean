import ExactCVP.ReleaseTinyFrontCost

/-!
# Prefix safety of the two current addresses

RawCache copies the incoming column and transform addresses from its
arguments back to 244 and 245. These are real writes. To prove preservation
also inside its setup block we track the values after individual instructions.
-/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {P : Program} {s b r z g u v : State}

/-- An invariant checked before each instruction and on exit. -/
def Throughout (I : Memory → Prop) : Ops → Memory → Prop
  | [], mem => I mem
  | op :: ops, mem => I mem ∧ Throughout I ops ((op.lower bank 0).eval mem false)

theorem block_prefix {W : Window} {I : Memory → Prop} {ops : Ops}
    (safe : safeBlock W ops s.mem) (inv : Throughout I ops s.mem)
    (live : s.halted = false) (here : At P s.pc (GramRAM.code (block ops) s.pc))
    {j : ℕ} (hj : j ≤ ops.length) (hv : v ∈ (run P j s).support) : I v.mem := by
  induction ops generalizing j s with
  | nil =>
    have e : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    have eq : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    exact eq.symm ▸ inv
  | cons op ops ih =>
    cases j with
    | zero =>
      have eq : v = s := (PMF.mem_support_pure_iff _ _).mp hv
      rw [eq]
      exact inv.1
    | succ j =>
      obtain ⟨b, mem, pc, alive, path⟩ := Steps.atom op safe.1 safe.2.1 s rfl
      have head := (path P live here.first _ le_rfl).run
      rw [Nat.add_comm j 1, LinftySVP.Algorithm.run_add, head, PMF.pure_bind] at hv
      apply ih (s := b) _ _ (alive live) _ (Nat.le_of_succ_le_succ hj) hv
      · rw [mem]
        exact safe.2.2
      · rw [mem]
        exact inv.2
      · rw [pc]
        exact here.second

def Current (a : Bases) (mem : Memory) : Prop :=
  mem 244 = (a.cols : ℤ) ∧ mem 245 = (a.change : ℤ)

theorem rows_current {s u : Memory} (header : Header c L m n D a n s)
    (lay : Layout L m n a) (fr : SameOutside (rowsWrites a m n) s u) : Current a u := by
  have low := ProjectRows.free_high lay
  have lower : a.free ≤ ProjectRows.q a m n 0 := by
    rw [ProjectRows.q_eq a m (Nat.zero_le _)]
    omega
  refine ⟨(fr _ ?_).trans header.cols, (fr _ ?_).trans header.change⟩ <;>
    simp only [rowsWrites, Finset.mem_union, resetWrites, rawWrites, Finset.mem_insert,
      Finset.mem_singleton, ProjectRows.mem_writes] <;> omega

theorem setup_current (args : RawCache.Registers a.cols a.change (f a m n) m n D z.mem)
    (old : Current a z.mem) : Throughout (Current a) RawCache.setupOps z.mem := by
  simp [Throughout, RawCache.setupOps, Current, Named.Op.lower, eval, Finsupp.update_apply,
    old.1, old.2, args.cols, args.change]

theorem cache_current (rows : Rows a X y D z.mem) (old : Current a z.mem)
    (den : bits D ≤ w) (live : z.halted = false)
    (here : At P z.pc (RawCache.program z.pc))
    (done : RawCache.Execution P z g a.cols a.change (f a m n) D X y w)
    {j : ℕ} (hj : j ≤ RawCache.ticks m n) (hv : v ∈ (run P j z).support) :
    Current a v.mem := by
  by_cases early : j ≤ 12
  · have lay := rows.input.layout
    have uf : a.change ≤ f a m n := (Nat.le_add_right ..).trans lay.transform
    have safe := RawCache.setup_safe (lay.cache w) uf rows.input.regs
      (RawCache.den_fits (f a m n) m n den)
    exact block_prefix safe (setup_current rows.input.regs old) live
      (RawCache.placement here).1 early hv
  · have installed := done.installed j (by omega) hj v hv
    exact ⟨installed.cols, installed.change⟩

#print axioms block_prefix
#print axioms rows_current
#print axioms setup_current
#print axioms cache_current
end CVPRelease.TinyFront
