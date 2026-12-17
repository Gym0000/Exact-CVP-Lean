import ExactCVP.ReleaseAuxFinishReturn

/-! Frames through every supported prefix of the completion, and the
caller-independent library judgment for the combined text. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open TabAllocate (capacity top)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {m step j : ℕ} {t : Batch} {D : Problem m t.n} {xs : List t.Row}
    {P : Program} {old : Memory} {a b z : State}

namespace Execution
variable (e : Execution P t D xs a b z j)
include e

theorem prefixes (r : ForestLoop.Ready t old step 0 xs a) :
    ∀ i ≤ 24+j, ∀ v ∈ (run P i a).support,
      SameOutside (D.writes t.base (cursor a) xs) a.mem v.mem ∧
      Kept (cursor a) a.mem v.mem ∧ Kept t.base old v.mem ∧
      AppendRoots.Controller t.base 0 xs v.mem ∧
      Guest.Clean (cursor a + capacity xs.length t.n) v.mem := by
  intro i le v hv
  have fr := e.path.prefixFrame i le v hv
  have hk := TabSelect.distinct_le xs
  have hr := TabSelect.answer_le D.c D.A D.t D.qSq xs
  have high := r.positive
  have low (q : ℕ) (reg : (117 ≤ q ∧ q ≤ 119) ∨ (150 ≤ q ∧ q < 160)) :
      v.mem q = a.mem q := by
    apply fr
    rw [Problem.writes, Finset.mem_union, not_or]
    refine ⟨by simp only [touched,Finset.mem_insert,mem_rg]; omega,fun hit => ?_⟩
    have lo := (TabAllocate.location hk hr hit).resolve_right (by simp only [Problem.bases]; omega)
    rcases Finset.mem_union.mp lo with pre | sel
    · rw [TabAllocate.mem_prepWrites] at pre
      omega
    · have := TabAllocate.selector_gap sel
      omega
  have away (q : ℕ) (lo : 256 < q)
      (out : q < cursor a ∨ cursor a + capacity xs.length t.n ≤ q) : v.mem q = a.mem q := by
    apply fr
    rw [Problem.writes, Finset.mem_union, not_or]
    refine ⟨by simp only [touched,Finset.mem_insert,mem_rg]; omega,fun hit => ?_⟩
    rcases TabAllocate.location hk hr hit with reg | buf
    · exact lo.not_ge (TabAllocate.regs_low reg)
    · simp only [Problem.bases,TabAllocate.top_eq] at buf
      omega
  have kept : Kept (cursor a) a.mem v.mem :=
    ⟨fun q h u => low q (.inr ⟨h,u⟩),fun q h u => away q h (.inl u)⟩
  refine ⟨fr,kept,(kept_ready r).trans kept (base_le r),
    r.control.keep (fun q h u => low q (.inl ⟨h,u⟩)) ?_,?_⟩
  · intro q lo up
    have := r.high
    have room : AppendRoots.cursor t.base xs ≤ cursor a :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (count_le r)) _).trans r.low
    exact kept.old _ (by omega) (up.trans_le room)
  · intro q h
    exact (away _ (by omega) (.inr h)).trans (r.clean _ (by omega))

theorem kept (r : ForestLoop.Ready t old step 0 xs a) : Kept t.base old z.mem :=
  (e.prefixes r _ le_rfl z (by rw [e.path.path]; simp)).2.2.1

theorem metadata (r : ForestLoop.Ready t old step 0 xs a) (h : D.Saved (t.base-8) old) :
    D.Saved (t.base-8) z.mem :=
  h.keep (by have := r.high; omega) (e.kept r)

theorem paid_within (r : ForestLoop.Ready t old step 0 xs a) {w : ℕ}
    (fit : D.width xs ≤ w) :
    FlagImage.Local P a z (clock (t.last step) a.pc m t.n t.slots w) := by
  have bound := clock_mono a.pc m t.n r.upper (count_le r) fit
  obtain ⟨k,hk,law⟩ := e.paid.run
  exact ⟨⟨k,hk.trans bound,law⟩,e.time.trans (Nat.add_le_add_left bound _),e.path.live⟩

theorem end_bound (r : ForestLoop.Ready t old step 0 xs a) :
    cursor z = cursor a + capacity xs.length t.n ∧
    cursor z ≤ t.base + (t.slots*t.n + t.count*step + capacity t.slots t.n) := by
  have eq : cursor z = cursor a + capacity xs.length t.n := by
    rw [cursor, e.result.free, Int.toNat_natCast]
  have le := Nat.add_le_add r.upper (Nat.mul_le_mul_right (2*t.n+3) (count_le r))
  rw [eq]
  exact ⟨rfl,by simpa only [Batch.last,Batch.start,capacity,Nat.add_assoc] using le⟩

theorem resume (fuel : ℕ) : run P (24+j+fuel) a = run P fuel z := by
  rw [LinftySVP.Algorithm.run_add, e.path.path, PMF.pure_bind]

end Execution

theorem finish_run (r : ForestLoop.Ready t old step 0 xs a) (record : D.Saved (t.base-8) old) :
    Runs (TabAllocate.window (cursor a) m t.n xs.length (D.width xs)) caller a.mem
      (Problem.ticks (m := m) xs) (D.writes t.base (cursor a) xs)
      (fun v => D.Handoff t.base (cursor a) xs v ∧ Kept t.base old v ∧ D.Saved (t.base-8) v) := by
  let s : State := {a with pc := 0}
  have ready : ForestLoop.Ready t old step 0 xs s := r.change r.live rfl
  obtain ⟨_,_,_,e⟩ := placed ready record (At.self (program 0))
  exact e.runs.mono (Finset.Subset.refl _) e.path.bound
    fun v _ ⟨eq,out⟩ => ⟨out,eq.symm ▸ e.kept ready,eq.symm ▸ e.metadata ready record⟩

/-- Branch-local handoff with exact instruction bill, actual count price
and preserved high words at every supported prefix. -/
theorem finish (r : ForestLoop.Ready t old step 0 xs a) (record : D.Saved (t.base-8) old)
    (site : At P a.pc (program a.pc)) :
    let G := cursor a
    let u := xs.length
    let w := D.width xs
    let E := D.writes t.base G xs
    ∃ b z j, Execution P t D xs a b z j ∧
      run P (24+j) a = PMF.pure z ∧ z.pc = a.pc+485 ∧ z.halted = false ∧
      PrefixIn caller a.mem (24+j) E ∧ SameOutside E a.mem z.mem ∧
      WritePrefix P a (24+j) E ∧ DenomRAM.Billed P a z (24+j) ∧
      PrefixBounds P a (24+j) (top G u t.n) (TabAllocate.wordLimit G (a.pc+24) m t.n u w) ∧
      24+j ≤ (u+1)*rate m t.n w u.size ∧ z.time ≤ a.time + clock G a.pc m t.n u w ∧
      z.mem 113 = a.mem 113 + (capacity u t.n : ℤ) ∧
      D.Handoff t.base G xs z.mem ∧ Kept t.base old z.mem ∧ D.Saved (t.base-8) z.mem ∧
      ∀ i ≤ 24+j, ∀ v ∈ (run P i a).support, Kept t.base old v.mem ∧
        AppendRoots.Controller t.base 0 xs v.mem ∧ Guest.Clean (G + capacity u t.n) v.mem := by
  obtain ⟨b,z,j,e⟩ := placed r record site
  exact ⟨b,z,j,e,e.path.path,e.pc,e.path.live,e.actual.writes,e.actual.frame,e.path.writes,
    e.bill,e.words,e.path.steps,e.time,(e.growth r).1,e.result,e.kept r,e.metadata r record,
    fun i le v hv => (e.prefixes r i le v hv).2.2⟩

#print axioms Execution.prefixes
#print axioms Execution.end_bound
#print axioms finish_run
#print axioms finish
end CVPRelease.AuxFinish
