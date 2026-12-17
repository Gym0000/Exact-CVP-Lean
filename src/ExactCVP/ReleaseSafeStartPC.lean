import ExactCVP.ReleaseSafeStartTape

/-!
# The first fetch of either arm

Removing both continuations from the host leaves the whole entry run
unchanged, including the last jump. Its target may lie outside the shorter
image, since execution stops before fetching that target.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n k i b e : ℕ} {P Q : Program} {s z v : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

private theorem take_at (place : At P e Q) (le : e + Q.length ≤ b) :
    At (P.take b) e Q := by
  intro j hj
  rw [List.getElem?_take_of_lt (by omega : e+j < b)]
  exact place j hj

private theorem take_prefix (P : Program) (b : ℕ) : At P 0 (P.take b) := by
  intro i hi
  rw [List.length_take] at hi
  rw [Nat.zero_add, List.getElem?_take_of_lt (by omega : i < b)]

private theorem agree_take (h : run (P.take b) k s = PMF.pure v) (live : v.halted = false)
    (law : run P k s = PMF.pure z) : v = z := by
  have hv : v ∈ (run P k s).support := by
    rw [Input.run_extension h live (take_prefix P b) le_rfl, h]; simp
  rwa [law, PMF.mem_support_pure_iff] at hv

namespace Entry

variable (h : Entry P s z c B t yes no k)
include h

theorem cut_run : run (P.take (s.pc+178)) k s = PMF.pure z := by
  let Q := P.take (s.pc+178)
  have goal : ∃ v, run Q k s = PMF.pure v ∧ v.halted = false := by
    obtain ⟨j, x, y, clock, f⟩ := h.stages
    have load : At Q 0 (P.take (s.pc+88)) :=
      take_at (take_prefix P _) (by rw [List.length_take]; omega)
    have raw := (f.cut.link load).law
    have after := h.place.right
    rw [Input.code_length] at after
    have loopAt : At Q x.pc (moveCode x.pc) := by
      rw [f.loader.pc]
      exact take_at after.left (by rw [move_length]; omega)
    obtain ⟨y', move, _, _, _⟩ := move_placed (fits_input c B t) f.counters f.loader.words
      f.loader.result.count (nonempty B t) f.loader.live loopAt le_rfl
    have same := agree_take move.span.run move.live f.move.span.run
    subst y'
    have gateAt : At P y.pc (fragment ctl (lowered (gate c yes no)) y.pc) := by
      have here := after.right
      rw [move_length] at here
      rw [f.pc]
      exact here
    obtain ⟨r, _, _, _, publish, _, _, route⟩ := f.dispatch.stages
    have pubAt : At Q y.pc (fragment ctl (lowered (publishText c)) y.pc) :=
      take_at gateAt.first (by
        rw [LinftySVP.Algorithm.Structured.fragment_length, publish_size, f.pc]
        omega)
    obtain ⟨p, pm, pp, pl, prep⟩ := publish.steps y rfl
    have posted := prep Q move.live pubAt _ le_rfl
    have testAt : At Q p.pc (fragment ctl (lowered Branch.branchText) p.pc) := by
      rw [pp]
      exact take_at gateAt.second.first (by
        rw [LinftySVP.Algorithm.Structured.fragment_length, Branch.code_size, publish_size, f.pc]
        omega)
    obtain ⟨a₁, _, ap, al, branch⟩ := route.trace.steps p pm
    have tested := branch Q (pl move.live) testAt _ le_rfl
    have next : At P a₁.pc (fragment ctl (.ifPos 30 (lowered yes) (lowered no)) a₁.pc) := by
      rw [ap, pp]
      exact gateAt.second.second
    have head := (LinftySVP.Algorithm.Structured.Returning.if_parts next).1
    have lt : a₁.pc < s.pc+178 := by
      rw [ap, pp, f.pc, Branch.code_size, publish_size]
      omega
    have fetch : Q[a₁.pc]? = some (.jmpPos 30 (a₁.pc+(lowered no).size+3)) :=
      (List.getElem?_take_of_lt lt).trans head
    have last := test_run (al (pl move.live)) fetch
    rw [clock, tailTicks, gateTicks, Input.continue_run raw,
      Input.continue_run move.span.run, Input.continue_run posted.run,
      Input.continue_run tested.run]
    exact ⟨_, last, rfl⟩
  obtain ⟨v, hv, active⟩ := goal
  exact (agree_take hv active h.law) ▸ hv

theorem cut_prefix (hi : i ≤ k) : run P i s = run (P.take (s.pc+178)) i s :=
  Input.run_extension h.cut_run h.live (take_prefix P _) hi

/-- In particular neither arm has been fetched in an earlier iteration,
even if the caller has supplied randomized continuations. -/
theorem before_arm (hi : i < k) (hv : v ∈ (run P i s).support) : v.pc < s.pc + 178 := by
  have live := (h.prefix_mono hi.le hv).1
  rw [h.cut_prefix hi.le] at hv
  let Q := P.take (s.pc+178)
  by_contra! out
  have fetch : Q[v.pc]? = none :=
    List.getElem?_eq_none (by unfold Q; rw [List.length_take]; omega)
  have stop : LinftySVP.Algorithm.step Q v = PMF.pure {v with halted := true} := by
    simp only [LinftySVP.Algorithm.step, FasterSVP.RAM.step, live, Bool.false_eq_true,
      ite_false, fetch]
  obtain ⟨y, hy, rest⟩ := LinftySVP.Algorithm.run_support_extend Q s v hi.le hv
  rw [h.cut_run, PMF.mem_support_pure_iff] at hy
  subst y
  rw [show k-i = 1+(k-i-1) by omega, LinftySVP.Algorithm.run_add,
    LinftySVP.Algorithm.run_one, stop, PMF.pure_bind, LinftySVP.Algorithm.run_halted _ _ _ rfl,
    PMF.mem_support_pure_iff] at rest
  have active := h.live
  rw [rest] at active
  contradiction

end Entry

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.Entry.cut_run
#print axioms CVPRelease.SafeStart.Entry.before_arm
