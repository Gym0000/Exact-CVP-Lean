import ExactCVP.ReleaseCorrFrameAccess

/-! # Physical boundary cases and a dirty arena at any address -/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered (AtSteps)
open CVPBase.Distance.Rows (Layout)
open Correction (Ready Leg part count caller code at_pad)
open CVP.ResidentFuel (result)

variable {m n base cp up cap k D g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {P : Program} {s z : State}

private theorem four {N off : ℕ} {load : Bool}
    (r : Leg P s load base N cap cp off k z)
    (place : At P s.pc (part load off)) (live : s.halted = false) : k = 4 := by
  refine le_antisymm r.ticks (le_of_not_gt fun lt => ?_)
  have inside := transfer_within (k := k+1) place live lt
  have high := (inside k (Nat.lt_succ_self k) z (by rw [r.span.run]; simp)).2.1
  exact (lt_irrefl _) (r.pc ▸ high : s.pc+4 < s.pc+4)

/-- The exact duration of a zero-budget caller is 4 + 4 + 7 + 4.
The old counter, spill and work arrays are unconstrained. -/
theorem zero_cap (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = 0) :
    ∃ z, Call P s B t c us l base cp up 0 19 z ∧ AtSteps P 19 s (Avoids base) ∧
      z.mem 3 = -1 ∧ result n cp z.mem = none ∧ z.mem (base+count us+8) = 0 := by
  obtain ⟨k, z, r, miss⟩ := run_isolated (cap := 0) place live h room reg
  have dur : k = 19 := by
    obtain ⟨a, x, b, y, d, w, f, rfl, save, fill, body, restore⟩ := r.segments
    have first := four save place.left.left live
    have second := four fill (by rw [save.pc]; exact place.left.right.left) save.live
    have final := four restore (by
      rw [body.pc, fill.pc, save.pc]
      have last := place.right
      rw [List.length_append, Correction.once_length] at last
      exact last) body.live
    have inner : At P y.pc (code y.pc) := by
      rw [fill.pc, save.pc]; exact place.left.right.right
    have ready := fill.ready (save.ready h (by decide) room) le_rfl (by omega)
    obtain ⟨_, seven, _⟩ := Correction.zero_cap inner fill.live ready fill.value
    have lim : d ≤ 7 := by simpa [CVP.ResidentFuel.stepBound] using body.duration
    have lower : 7 ≤ d := by
      by_contra! lt
      have := (seven.inside d lt w (by rw [body.law]; simp)).2.1
      have := body.pc
      omega
    omega
  subst k
  exact ⟨z, r, miss, r.tag.trans (by rfl), r.outcome, r.remaining⟩

/-- With either dimension zero all moves tie, even for a nonempty
move table. A positive budget pays for just one confirming pass. -/
theorem zero_dimension (empty : m = 0 ∨ n = 0)
    (r : Framed P s B t c us l base cp up (cap+1) k z D g v A) :
    z.mem 3 = 0 ∧ result n cp z.mem = some c ∧ CVP.ResidentRound.point n cp z.mem = c ∧
      z.mem (base+count us+8) = ↑cap := by
  have stop : CVP.FixedMoves.index B t us c = 0 := by
    apply (CVP.FixedMoves.chosen_spec B t us c).stop.mpr
    intro x _
    rcases empty with rfl | rfl <;> simp [CVPBase.Distance.squared]
  have answer : CVP.FixedMoves.correct B t us (cap+1) c = (some c, 1) := by
    simp [CVP.FixedMoves.correct, stop]
  have fixed := (CVP.FixedMoves.stationary_iff B t us c).mpr stop
  refine ⟨?_, ?_, r.current.trans (Function.iterate_fixed fixed _), ?_⟩
  · rw [r.tag, answer]; rfl
  · rw [r.outcome, answer]
  · rw [r.remaining, answer, Nat.add_sub_cancel]

/-- The saved cap is left in the spill slot as well as register 28. -/
theorem Framed.spill (r : Framed P s B t c us l base cp up cap k z D g v A)
    (room : base+count us+9 < l.coeff) : z.mem (base+count us+9) = ↑cap := by
  obtain ⟨_, _, _, _, _, _, _, _, save, fill, body, restore⟩ := r.segments
  have := r.next.low
  exact (restore.kept _ (by omega) (by omega) (by simp; omega)).trans
    ((body.output.gap _ (Nat.le_add_right ..) room (by omega)).trans
      ((fill.kept _ (by omega) (by omega) (by simp [count])).trans save.value))

/-- Enter a high arena with an arbitrary previous image and arbitrary
clocks. This supplies a concrete input memory and the full placed call. -/
theorem dirty_run {e : ℕ} (place : At P e (caller e)) (low : 30 ≤ base)
    (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (c : Fin n → ℤ)
    (us : List (Fin n → ℤ)) (cap clock peak : ℕ) (f : ℕ → ℤ) :
    let N := count us
    let M := N+(base-30)+1
    let l := CVP.ResidentPack.layout m n M
    let p := CVP.ResidentPack.cp n M
    let q := CVP.ResidentPack.up m n M
    ∃ s z : State, ∃ k, s.pc = e ∧ s.time = clock ∧ s.peak = peak ∧ s.halted = false ∧
      s.mem 28 = ↑cap ∧ Dirty base N p f s.mem ∧ Ready B t c us l base p q s.mem ∧
      base+N+9 < l.coeff ∧ Call P s B t c us l base p q cap k z ∧
      AtSteps P k s (Avoids base) ∧
      ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, 30 ≤ i → i < base → y.mem i = f i := by
  intro N M l p q
  obtain ⟨u, h, room, reg, dirty⟩ := resident B t c us cap low f
  let s : State := ⟨e,u,false,clock,peak⟩
  obtain ⟨k, z, call, miss⟩ := run_isolated (s := s) place rfl h room reg
  exact ⟨s, z, k, rfl, rfl, rfl, rfl, reg, dirty, h, room, call, miss,
    fun _ le _ hy i lo hi => (call.gap le hy i lo hi).trans (dirty.prior i lo hi)⟩

/-- Both dimensions zero, a nonzero entry, an understated incoming peak,
and arbitrary signed prior words including both endpoints of the live gap. -/
theorem empty_high (f : ℕ → ℤ) (cap : ℕ) :
    let P := List.replicate 37 (.halt : LinftySVP.Algorithm.Instr) ++ caller 37
    ∃ s z : State, ∃ k, s.pc = 37 ∧ s.time = 19 ∧ s.peak = 0 ∧
      s.mem 267 = f 267 ∧ s.mem 268 = f 268 ∧
      run P k s = PMF.pure z ∧ z.pc = 169 ∧ z.halted = false ∧
      result 0 269 z.mem = some 0 ∧ z.mem 3 = 0 ∧ z.mem 267 = ↑cap ∧
      z.mem 268 = ↑(cap+1) ∧ z.mem 28 = ↑(cap+1) ∧ AtSteps P k s (Avoids 258) ∧
      ∀ j ≤ k, ∀ y ∈ (run P j s).support, ∀ i, 30 ≤ i → i < 258 → y.mem i = f i := by
  intro P
  have place : At P 37 (caller 37) := at_pad _ _
  obtain ⟨s, z, k, pc, clock, peak, _, _, dirty, _, room, call, miss, kept⟩ :=
    dirty_run place (base := 258) (by decide) (0 : Matrix (Fin 0) (Fin 0) ℚ)
      0 0 [] (cap+1) 19 0 f
  obtain ⟨tag, yes, left⟩ := Correction.empty_moves call.segments
  exact ⟨s, z, k, pc, clock, peak, dirty.work 267 le_rfl (by decide),
    dirty.work 268 (by decide) (by decide), call.law, by rw [call.pc, pc],
    call.live, yes, tag, left, call.spill room, call.permanent, miss, kept⟩

end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.zero_cap
#print axioms CVPRelease.CorrFrame.zero_dimension
#print axioms CVPRelease.CorrFrame.Framed.spill
#print axioms CVPRelease.CorrFrame.dirty_run
#print axioms CVPRelease.CorrFrame.empty_high
