import ExactCVP.ReleaseCorrectionLink

/-! # Saving the permanent cap across the real loop -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run WellFormed space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib.Compose (writePrefix_append)
open CVPBase.Distance.Rows (Layout)
open CVP.ResidentRound (point)
open CVP.ResidentFuel (result stepBound)
open CVP.FixedMoves (correct walk)

variable {base cap cp j k m n up : ℕ} {P : Program} {s v z : State}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {l : Layout}

/-- The four actual segments in one host, including all intermediate states. -/
def Called (P : Program) (s : State) (B : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin m → ℚ) (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (l : Layout)
    (base cp up cap k : ℕ) (z : State) : Prop :=
  ∃ a u b v d w f, k = a+b+d+f ∧
    Leg P s false base (count us) cap cp 9 a u ∧
    Leg P u false base (count us) cap cp 8 b v ∧
    Returned P v B t c us l base cp up cap d w ∧
    Leg P w true base (count us) cap cp 9 f z

namespace Called

variable (r : Called P s B t c us l base cp up cap k z)
include r

theorem law : run P k s = PMF.pure z := by
  obtain ⟨_, _, _, _, _, _, _, rfl, a, b, d, f⟩ := r
  rw [Nat.add_assoc, Nat.add_assoc, Input.continue_run a.span.run,
    Input.continue_run b.span.run, Input.continue_run d.law, f.span.run]

theorem resume (j : ℕ) : run P (k+j) s = run P j z := Input.continue_run r.law j

theorem pc : z.pc = s.pc+132 := by
  obtain ⟨_, _, _, _, _, _, _, _, a, b, d, f⟩ := r
  rw [f.pc, d.pc, b.pc, a.pc]

theorem live : z.halted = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, f⟩ := r
  exact f.live

theorem well : WellFormed z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, f⟩ := r
  exact f.well

theorem peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  obtain ⟨_, u, b, v, d, w, f, _, head, fill, body, tail⟩ := r
  have rest : run P (b+d+f) u = PMF.pure z := by
    rw [Nat.add_assoc, Input.continue_run fill.span.run, Input.continue_run body.law, tail.span.run]
  have supp : z ∈ (run P (b+d+f) u).support := by rw [rest]; simp
  have pay := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P _ u z head.well supp
  have mono := (FasterSVP.RAM.run_mono P _ u z supp).1
  have init := (FasterSVP.RAM.run_mono P _ s u
    (by rw [head.span.run]; simp : u ∈ (run P _ s).support)).1
  have := head.peak
  omega

theorem writes : WritePrefix P s k (Finset.range (cp+n)) := by
  obtain ⟨_, _, _, _, _, _, _, rfl, a, b, d, f⟩ := r
  rw [Nat.add_assoc, Nat.add_assoc]
  exact writePrefix_append a.span.run (a.high n) (writePrefix_append b.span.run (b.high n)
    (writePrefix_append d.law d.writes (f.high n)))

theorem frame : SameOutside (Finset.range (cp+n)) s.mem z.mem :=
  r.writes.frame k le_rfl z (by rw [r.law]; simp)

theorem duration : k ≤ stepBound m n (count us) cap + 12 := by
  obtain ⟨_, _, _, _, _, _, _, rfl, a, b, d, f⟩ := r
  have := a.ticks
  have := b.ticks
  have := d.duration
  have := f.ticks
  omega

theorem permanent : z.mem 28 = ↑cap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, f⟩ := r
  exact f.value

theorem next (room : base+count us+9 ≤ l.coeff) :
    Ready B t (walk B t us c cap) us l base cp up z.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d, f⟩ := r
  rw [← d.current]
  exact f.ready_restore ⟨d.output.next, room⟩

theorem current : point n cp z.mem = walk B t us c cap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d, f⟩ := r
  have lo := d.output.next.source.header.low
  have high := d.output.next.source.currentLow
  have room := d.output.next.room
  rw [← d.current]
  exact funext fun j => f.kept (cp+j.val) (by omega) (by omega) (by simp; omega)

theorem result_eq : result n cp z.mem = (correct B t us cap c).1 ∧
    z.mem 3 = (if (correct B t us cap c).1 = none then -1 else 0) ∧
    z.mem (base+count us+8) = ↑(cap-(correct B t us cap c).2) := by
  have pt := r.current
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d, f⟩ := r
  have lo := d.output.next.source.header.low
  have tag := f.kept 3 (by decide) (by decide) (by simp)
  refine ⟨?_, ?_, (f.kept (base+count us+8) (by omega) (by omega)
    (by simp; omega)).trans d.output.remaining⟩
  · rw [← d.output.outcome, result, result, tag, pt, d.current]
  · rw [tag]
    split
    · exact d.exhausted.mpr (by assumption)
    · exact d.output.tag.resolve_right (mt d.exhausted.mp (by assumption))

theorem registers (i : ℕ) (lo : 18 ≤ i) (hi : i < 28) : z.mem i = s.mem i := by
  obtain ⟨_, _, _, _, _, _, _, _, a, b, d, f⟩ := r
  have := d.output.next.source.header.low
  exact (f.kept i (by omega) (by omega) (by simp; omega)).trans
    ((d.output.registers _ lo hi).trans ((b.kept i (by omega) (by omega) (by simp; omega)).trans
      (a.kept i (by omega) (by omega) (by simp; omega))))

theorem descriptor (i : ℕ) (hi : i ≤ 7) :
    z.mem (base+count us+i) = s.mem (base+count us+i) := by
  obtain ⟨_, _, _, _, _, _, _, _, a, b, d, f⟩ := r
  have := d.output.next.source.header.low
  exact (f.kept _ (by omega) (by omega) (by simp; omega)).trans
    ((d.descriptor i hi).trans ((b.kept _ (by omega) (by omega) (by simp; omega)).trans
      (a.kept _ (by omega) (by omega) (by simp; omega))))

end Called
end CVPRelease.Correction

#print axioms CVPRelease.Correction.Called.result_eq
#print axioms CVPRelease.Correction.Called.peak
