module

public import LinftySVP.Algorithm.Constructors.ResourceRules
public import LinftySVP.Algorithm.LinkedSourceBounds
@[expose] public section


/-! Prefix resources for returning calls in the same physical caller.

The continuation is indexed by each supported *actual* return count. Every
observation horizon is covered, including horizons before any return. Ambient
envelopes make widening sound without asking a continuation to satisfy a
smaller envelope. No executable, stopping law, or loop constructor is added.
-/
noncomputable section

namespace LinftySVP.Algorithm.Constructors.ResourceRulesReturning
open Structured LinkedBounds Resources

theorem one (P : Program) (s : State) (i : Instr) (cells width : ℕ)
    (hi : P[s.pc]? = some i)
    (hb : WordRAM.Compiler.InstructionBounds cells width s.mem i) :
    PrefixBounds P s 1 cells width := by
  intro k hk u hu _ j hj
  have hk : k = 0 := by omega
  subst k
  have hu := (PMF.mem_support_pure_iff _ _).mp hu
  subst u
  have he : j = i := Option.some.inj (hj.symm.trans hi)
  subst j
  exact hb

theorem transfer_prefix (P : Program) (s : State) (control target cells width : ℕ)
    (hr : s.halted = false) (hp : At P s.pc [.const control 1, .jmpPos control target])
    (hc : control < cells) (hw : 1 ≤ width) : PrefixBounds P s 2 cells width := by
  have hconst : P[s.pc]? = some (.const control 1) := by simpa using hp 0 (by simp)
  have hfirst := one P s (.const control 1) cells width hconst ⟨hc,hw⟩
  have he : run P 1 s = PMF.pure (constState s control 1) := by
    rw [run_one]
    exact step_const P s control 1 hr hconst
  change PrefixBounds P s (1+1) cells width
  apply hfirst.append he
  intro t ht
  have ht := (PMF.mem_support_pure_iff _ _).mp ht
  subst t
  apply one P (constState s control 1) (.jmpPos control target) cells width _ hc
  simpa [constState, FasterSVP.RAM.State.advance] using hp 1 (by simp)

end LinftySVP.Algorithm.Constructors.ResourceRulesReturning
