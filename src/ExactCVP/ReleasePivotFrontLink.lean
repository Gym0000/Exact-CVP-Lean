import ExactCVP.ReleasePivotFrontRun

/-!
# Matching a placed run with its composable certificate

At a live exit just past the image there can be only one physical return
time. Extending this image by the caller's continuation preserves every
earlier fetch, including indirect writes and their costs.
-/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

namespace Link

variable {P Q : Prog} {s u v : RamState} {b j k L : ℕ} {W : Window} {t : Text}
    {E : Finset ℕ} {post : Mem → Prop}

theorem restrict (here : At P s.pc (fragment ctl (lowered t) s.pc)) :
    let Q := P.take (s.pc + (lowered t).size)
    At Q s.pc (fragment ctl (lowered t) s.pc) ∧ At P 0 Q := by
  intro Q
  constructor
  · intro a ha
    rw [LinftySVP.Algorithm.Structured.fragment_length] at ha
    unfold Q
    rw [List.getElem?_take_of_lt (Nat.add_lt_add_left ha s.pc)]
    exact here a (by rw [LinftySVP.Algorithm.Structured.fragment_length]; exact ha)
  · intro a ha
    unfold Q at ha ⊢
    rw [List.length_take] at ha
    rw [Nat.zero_add,List.getElem?_take_of_lt (by omega : a < s.pc + (lowered t).size)]

theorem before (law : ramRun P k s = PMF.pure u) (live : u.halted = false)
    (early : j < k) (mem : v ∈ (ramRun P j s).support) (running : v.halted = false) :
    v.pc < P.length := by
  by_contra! past
  have missed := List.getElem?_eq_none past
  have halt : LinftySVP.Algorithm.step P v = PMF.pure {v with halted := true} := by
    simp only [LinftySVP.Algorithm.step,FasterSVP.RAM.step,running,Bool.false_eq_true,
      ite_false,missed]
  obtain ⟨x,hx,rest⟩ := LinftySVP.Algorithm.run_support_extend P s v early.le mem
  rw [law,PMF.mem_support_pure_iff] at hx
  subst x
  rw [show k-j = 1+(k-j-1) by omega,LinftySVP.Algorithm.run_add,
    LinftySVP.Algorithm.run_one,halt,PMF.pure_bind,LinftySVP.Algorithm.run_halted _ _ _ rfl,
    PMF.mem_support_pure_iff] at rest
  rw [rest] at live
  contradiction

/-- Recover the exact memory-level certificate for this particular clock. -/
theorem identify (path : Runs W t s.mem b E post)
    (live : s.halted = false) (here : At P s.pc (fragment ctl (lowered t) s.pc))
    (law : ramRun P k s = PMF.pure u) (running : u.halted = false)
    (pc : u.pc = s.pc + (lowered t).size) (last : P.length ≤ u.pc) :
    Edge.ExactRun W t s.mem u.mem k E := by
  obtain ⟨m,j,steps,_,_,fr,pre⟩ := path
  obtain ⟨v,eq,vpc,alive,span⟩ := steps s rfl
  have other := (span P live here _ le_rfl).run
  have hu : u ∈ (ramRun P k s).support := by rw [law]; simp
  have hv : v ∈ (ramRun P j s).support := by rw [other]; simp
  have hkj : k = j := by
    rcases lt_trichotomy k j with lt | same | gt
    · exact (last.not_gt (before other (alive live) lt hu running)).elim
    · exact same
    · have := before law running gt hv (alive live)
      omega
  subst j
  rw [law,PMF.mem_support_pure_iff] at hv
  subst v
  rw [eq]
  exact ⟨steps,fr,pre⟩

theorem fetch (law : ramRun Q k s = PMF.pure u) (live : u.halted = false)
    (link : At P 0 Q) (early : j < k) (hv : v ∈ (ramRun P j s).support)
    (running : v.halted = false) :
    v ∈ (ramRun Q j s).support ∧ P[v.pc]? = Q[v.pc]? := by
  rw [CVPRelease.Input.run_extension law live link early.le] at hv
  have eq := link v.pc (before law live early hv running)
  rw [Nat.zero_add] at eq
  exact ⟨hv,eq⟩

theorem span (h : Span W L Q s u k) (live : u.halted = false)
    (link : At P 0 Q) : Span W L P s u k := by
  refine ⟨(CVPRelease.Input.run_extension h.run live link le_rfl).trans h.run,?_,h.time⟩
  intro a ha y hy running op hop
  obtain ⟨mem,eq⟩ := fetch h.run live link ha hy running
  exact h.prefix a ha y mem running op (eq.symm.trans hop)

theorem targets (law : ramRun Q k s = PMF.pure u) (live : u.halted = false)
    (link : At P 0 Q) (pre : WritePrefix Q s k E) : WritePrefix P s k E := by
  intro a ha y hy running op hop
  obtain ⟨mem,eq⟩ := fetch law live link ha hy running
  exact pre a ha y mem running op (eq.symm.trans hop)

theorem returned (h : GramRAM.Placed W P s u t k E post)
    (pre : PrefixIn t s.mem k E) (bound : k ≤ b) : PivotUse.Returned W P s u t k b E post := by
  refine ⟨h,pre,bound,h.run_eq,fun _ hj _ hv => ⟨h.frame_at hj hv,h.live_at hj hv⟩,?_,?_⟩
  · intro L cap
    exact (h.time_bound cap).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (W.unit L) bound) _)
  · intro L cap wf
    exact (h.peak_bound cap wf).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ bound)) _)

theorem extend (h : PivotUse.Returned W Q s u t k b E post) (link : At P 0 Q) :
    PivotUse.Returned W P s u t k b E post :=
  returned ⟨h.placed.pc,h.placed.live,h.placed.result,h.placed.frame,
    targets h.actual h.placed.live link h.placed.targets,
    fun L cap => span (h.placed.span L cap) h.placed.live link⟩ h.prefixIn h.bound

#print axioms identify
#print axioms span
#print axioms extend

end Link
end CVPRelease.PivotFront
