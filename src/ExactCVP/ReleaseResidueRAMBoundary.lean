import ExactCVP.ReleaseResidueRAMBins

/-! Boundary executions on the same fixed physical fragment. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

/-- Both zero rank and unit modulus take an empty, successful attempt. -/
theorem empty_word (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) (unit : p^n = 1) :
    ∃ u, Ticket.Path w (writes dst n) residueText m u (31 + 13*n) [] ∧
      u 201 = 0 ∧ u 202 = 1 ∧ u 203 = 0 ∧ ∀ i : Fin n, u (dst+i.val) = 0 := by
  obtain ⟨u, f, r⟩ := residue_path hp small b e
  have len : width n p = 0 := by rw [width_eq n hp, unit]; decide
  have zero : raw p x = 0 := by
    have h := Nat.size_le.mp (raw_size p x)
    rw [len, pow_zero] at h
    omega
  have ok : raw p x < p^n := by omega
  have clock : ticks p x = 31 + 13*n := by
    unfold ticks branchTicks
    rw [len, ite_eq_left (show raw p x < Nat.pow p n from ok)]
    omega
  have noReads : reads src p x = [] := by
    have h := reads_addresses src p x
    rw [len, List.range'_zero] at h
    exact List.map_eq_nil_iff.mp h
  rw [clock, noReads] at f
  obtain ⟨chosen, cells⟩ := r.success ok
  refine ⟨u, f, by rw [r.len, len]; rfl, by rw [r.total, unit]; rfl,
    by rw [chosen, zero]; rfl, fun i => ?_⟩
  rw [cells, zero, Nat.zero_div, Nat.zero_mod, Nat.cast_zero]

theorem unit_modulus (b : Bounds w n H src dst) (e : Entry m 1 src dst x) :
    ∃ u, Ticket.Path w (writes dst n) residueText m u (31 + 13*n) [] ∧
      u 201 = 0 ∧ u 202 = 1 ∧ u 203 = 0 ∧ ∀ i : Fin n, u (dst+i.val) = 0 :=
  empty_word (by decide) (one_lt_pow₀ (by decide) (by omega)) b e (one_pow _)

theorem zero_rank {x : Tape 0 H} (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w 0 H src dst) (e : Entry m p src dst x) :
    ∃ u, Ticket.Path w (writes dst 0) residueText m u 31 [] ∧
      u 201 = 0 ∧ u 202 = 1 ∧ u 203 = 0 := by
  obtain ⟨u, f, len, total, val, _⟩ := empty_word hp small b e (pow_zero _)
  exact ⟨u, f, len, total, val⟩

namespace Boundary

/-- Build just the tagged region of a fixture over arbitrary old contents. -/
private theorem fixture (m : LinftySVP.Algorithm.Memory) (src : ℕ) (xs : List Bool) :
    ∃ v, Pilot.B.Tagged v src xs ∧ ∀ a, a < src ∨ src+xs.length ≤ a → v a = m a := by
  induction xs generalizing src with
  | nil => exact ⟨m, fun i => Fin.elim0 i, fun _ _ => rfl⟩
  | cons flag xs ih =>
    obtain ⟨v, data, kept⟩ := ih (src+1)
    refine ⟨v.update src (Pilot.B.tag flag), Pilot.B.drawTagged_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact data i
    · intro a ha
      rw [List.length_cons] at ha
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact kept _ (by omega)

/-- Every two-coordinate fixture can be installed while retaining arbitrary
old scratch, output and control cells. The output touches the tape's end. -/
theorem mount (m : LinftySVP.Algorithm.Memory) (p : ℕ) (x : Tape 2 0) (mult : ℤ) :
    ∃ v, Entry v p 258 292 x ∧ v 220 = 1 ∧ v 222 = mult ∧
      ∀ a ∈ writes 292 2, v a = m a := by
  obtain ⟨y, data, kept⟩ := fixture m 258 (List.ofFn x)
  let v := (((((((y.update 210 2).update 211 0).update 220 1).update 221 (p : ℤ)).update
    222 mult).update 223 258).update 225 292)
  refine ⟨v, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [v, Finsupp.update_apply]
  · simp [v, Finsupp.update_apply]
  · simp [v, Finsupp.update_apply]
  · simp [v, Finsupp.update_apply]
  · simp [v, Finsupp.update_apply]
  · intro i
    simp only [v, Finsupp.update_apply, ite_eq_right (show 258+i.val ≠ 225 by omega),
      ite_eq_right (show 258+i.val ≠ 223 by omega), ite_eq_right (show 258+i.val ≠ 222 by omega),
      ite_eq_right (show 258+i.val ≠ 221 by omega), ite_eq_right (show 258+i.val ≠ 220 by omega),
      ite_eq_right (show 258+i.val ≠ 211 by omega), ite_eq_right (show 258+i.val ≠ 210 by omega)]
    exact data i
  · simp [v, Finsupp.update_apply]
  · simp [v, Finsupp.update_apply]
  · intro a ha
    rw [mem_writes] at ha
    have h := kept a (by rw [List.length_ofFn, tape_length]; omega)
    simp [v, Finsupp.update_apply, h, show a ≠ 210 by omega, show a ≠ 211 by omega,
      show a ≠ 220 by omega, show a ≠ 221 by omega, show a ≠ 222 by omega,
      show a ≠ 223 by omega, show a ≠ 225 by omega]

theorem layout : Layout 2 0 258 292 := Layout.of_high (by decide) (by decide) (by decide)

def equalCut : Tape 2 0 := fun i => Nat.beq i.val 0 || Nat.beq i.val 3
def tooLarge : Tape 2 0 := fun _ => true
def leading : Tape 2 0 := fun i => !(Nat.beq i.val 0 || Nat.beq i.val 2)

/-- 1001 equals nine. The following zeros would be accepted if retried. -/
theorem equality_rejects (e : Entry m 3 258 292 equalCut) :
    ∃ u, Ticket.Path (window 2 0 258 292) (writes 292 2) residueText m u 123
        [(258,2), (259,1), (260,1), (261,2)] ∧ u 203 = 0 ∧ u 292 = 0 ∧ u 293 = 0 := by
  obtain ⟨u, path, r⟩ := residue_path (by decide) (by decide) layout.bounds e
  have cut : raw 3 equalCut = 9 := by decide
  obtain ⟨zero, out⟩ := r.rejected (by rw [cut]; decide)
  exact ⟨u, path, zero, out 0, out 1⟩

/-- 1111 is strictly above the cutoff. Its residue modulo nine would be six. -/
theorem overflow_rejects (e : Entry m 3 258 292 tooLarge) :
    ∃ u, Ticket.Path (window 2 0 258 292) (writes 292 2) residueText m u 123
        [(258,2), (259,2), (260,2), (261,2)] ∧ u 203 = 0 ∧ u 292 = 0 ∧ u 293 = 0 := by
  obtain ⟨u, path, r⟩ := residue_path (by decide) (by decide) layout.bounds e
  have cut : raw 3 tooLarge = 15 := by decide
  obtain ⟨zero, out⟩ := r.rejected (by rw [cut]; decide)
  exact ⟨u, path, zero, out 0, out 1⟩

/-- 0101 reads as five, with digits two then one. The trailing ones are ignored. -/
theorem leading_zero (e : Entry m 3 258 292 leading) :
    ∃ u, Ticket.Path (window 2 0 258 292) (writes 292 2) residueText m u 121
        [(258,1), (259,2), (260,1), (261,2)] ∧
      u 201 = 4 ∧ u 202 = 9 ∧ u 203 = 5 ∧ u 292 = 2 ∧ u 293 = 1 := by
  obtain ⟨u, path, r⟩ := residue_path (by decide) (by decide) layout.bounds e
  obtain ⟨ok, out⟩ := r.success (by decide)
  exact ⟨u, path, r.len, r.total, ok, out 0, out 1⟩

end Boundary

#print axioms empty_word
#print axioms unit_modulus
#print axioms zero_rank
#print axioms Boundary.mount
#print axioms Boundary.equality_rejects
#print axioms Boundary.overflow_rejects
#print axioms Boundary.leading_zero

end CVPRelease.ResidueRAM
