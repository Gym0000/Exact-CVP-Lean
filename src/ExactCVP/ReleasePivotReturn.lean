import ExactCVP.ReleaseHKZBlock
import RSA.RAM.Lib.Compose.Loop
import RSA.RAM.Lib.Build.Trace

/-!
# Uniqueness of the clock of a returning text

A placed fragment must return live, even if its very next instruction is
a halt. This pins down both the number of executed instructions and the
result memory independently of the auxiliary bounds in a window.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

private theorem pure_eq {s t : State} (h : PMF.pure s = PMF.pure t) : s = t :=
  (PMF.mem_support_pure_iff t s).mp (by rw [← h]; exact (PMF.mem_support_pure_iff s s).mpr rfl)

private theorem clock_le {P : Program} {s u v : State} {i j : ℕ}
    (p : run P i s = PMF.pure u) (q : run P j s = PMF.pure v)
    (hu : u.halted = false) (hv : v.halted = false) (stop : P[v.pc]? = some .halt) :
    i ≤ j := by
  by_contra! h
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i from h)
  rw [ha, run_add, run_add, q, PMF.pure_bind, run_one, step_halt _ _ hv stop,
    PMF.pure_bind, run_halted _ _ _ rfl] at p
  rw [← pure_eq p] at hu
  cases hu

/-- Two returning certificates for one fixed text and memory have the same
physical clock and memory, even if they use different resource bounds. -/
theorem steps_unique {w w' : Window} {t : Text} {m u v : Memory} {i j : ℕ}
    (p : Steps w t m u i) (q : Steps w' t m v j) : i = j ∧ u = v := by
  let s := init m
  let code := fragment ctl (lowered t) 0
  let P : Program := code ++ [.halt]
  have live : s.halted = false := rfl
  have place : At P s.pc (fragment ctl (lowered t) s.pc) := by
    change At P 0 code
    intro a ha
    rw [Nat.zero_add]
    exact List.getElem?_append_left ha
  have stop (x : State) (pc : x.pc = s.pc + (lowered t).size) : P[x.pc]? = some .halt := by
    have eq : x.pc = code.length := by
      rw [pc, show s.pc = 0 by rfl, Nat.zero_add, show code.length = _ from fragment_length ..]
    rw [eq, show P = code ++ [.halt] by rfl, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨x,hx,px,lx,sx⟩ := p s rfl
  obtain ⟨y,hy,py,ly,sy⟩ := q s rfl
  have f := (sx P live place _ le_rfl).run
  have g := (sy P live place _ le_rfl).run
  have eq := Nat.le_antisymm (clock_le f g (lx live) (ly live) (stop y py))
    (clock_le g f (ly live) (lx live) (stop x px))
  subst j
  exact ⟨rfl, hx.symm.trans ((congrArg FasterSVP.RAM.State.mem (pure_eq (f.symm.trans g))).trans hy)⟩

#print axioms steps_unique

end CVPRelease.Pivot
