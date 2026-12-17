import ExactCVP.ReleaseBatchSetupBounds

/-! Recover exact intermediate returns even when the component proofs use
different price windows. The equality of return times is forced by placement
in a host ending immediately at the return address. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory State Program WellFormed run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l b j t : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : State} {H S : Program}

open LinftySVP.Algorithm (run_add run_one step)
open LinftySVP.Algorithm.Structured (fragment fragment_seq)
open LinftySVP.Layered.Main (Text Window lowered ctl)
open LinftySVP.Layered.Main.Impl.Kit (Steps)

/-- Same states, PC and count at every embedding with this entry PC. -/
structure Passage (c : Text) (s u : State) (t : ℕ) : Prop where
  pc : u.pc = s.pc + (lowered c).size
  live : u.halted = false
  law : ∀ H, At H s.pc (fragment ctl (lowered c) s.pc) → run H t s = PMF.pure u

theorem passage {W : Window} {c : Text} {z : Memory}
    (path : Steps W c s.mem z t) (live : s.halted = false) :
    ∃ u, u.mem = z ∧ Passage c s u t := by
  obtain ⟨u,mem,pc,alive,span⟩ := path s rfl
  exact ⟨u,mem,pc,alive live,fun H site => (span H live site _ le_rfl).run⟩

theorem Passage.seq {c d : Text} (first : Passage c s u t) (last : Passage d u v j) :
    Passage (.seq c d) s v (t+j) := by
  refine ⟨?_,last.live,?_⟩
  · rw [last.pc,first.pc,Nat.add_assoc]
    rfl
  intro P site
  change At P s.pc (fragment ctl (.seq (lowered c) (lowered d)) s.pc) at site
  rw [fragment_seq] at site
  have pl := site.right
  rw [LinftySVP.Algorithm.Structured.fragment_length, ← first.pc] at pl
  rw [run_add, first.law P site.left, PMF.pure_bind, last.law P pl]

theorem no_extra (ret : run H t s = PMF.pure u) (live : u.halted = false)
    (prior : run H j s = PMF.pure v) (none : H[v.pc]? = Option.none) : t ≤ j := by
  by_contra! lt
  have stopped : {v with halted := true} ∈ (run H (j+1) s).support := by
    rw [run_add,prior,PMF.pure_bind,run_one]
    have path : step H v = PMF.pure {v with halted := true} := by
      have alive := MatVec.live_prefix ret live lt.le
        (show v ∈ (run H j s).support by rw [prior]; simp)
      simp [step,FasterSVP.RAM.step,alive,none]
    rw [path,PMF.mem_support_pure_iff]
  exact Bool.false_ne_true (MatVec.live_prefix ret live lt stopped).symm

theorem Passage.unique {c : Text} (one : Passage c s u t) (two : Passage c s v j) :
    t = j ∧ u = v := by
  let P := List.replicate s.pc FasterSVP.RAM.Instr.halt ++ fragment ctl (lowered c) s.pc
  have site : At P s.pc (fragment ctl (lowered c) s.pc) := by
    intro i _
    simp [P, List.getElem?_append_right]
  have first := one.law P site
  have last := two.law P site
  have eq : t = j :=
    Nat.le_antisymm (no_extra first one.live last (List.getElem?_eq_none (by simp [P,two.pc])))
      (no_extra last two.live first (List.getElem?_eq_none (by simp [P,one.pc])))
  subst j
  exact ⟨rfl, (PMF.mem_support_pure_iff _ _).mp
    (show u ∈ (PMF.pure v).support by rw [← last,first]; simp)⟩

theorem Run.passage (h : Run H s u t x free n w e X Q) : Passage text s u t := by
  obtain ⟨v,_,path⟩ := BatchSetup.passage h.steps h.live
  have eq : v = u := (PMF.mem_support_pure_iff _ _).mp (show v ∈ (PMF.pure u).support by
    rw [← h.physical.law, path.law H h.site]
    simp)
  exact eq ▸ path

#print axioms Passage.seq
#print axioms Passage.unique
#print axioms Run.passage

end CVPRelease.BatchSetup
