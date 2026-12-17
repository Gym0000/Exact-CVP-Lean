import ExactCVP.ReleaseSafeStartTape

/-!
# Boundary runs of the same fixed image

The long zero-rank example puts a negative numerator in the compiler's
control cell and three negative numerators in the public input registers.
The rank gate really does replace 256 with one. The relocated numerators
and positive denominators remain intact.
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

variable {m n k : ℕ} {c : Schedule} {P : Program} {z v : State}

/-- Successive row counts put a numerator exactly at each threatened cell. -/
theorem collision_edges :
    30 + Input.fieldCount 84 0 = 200 ∧ 30 + Input.fieldCount 85 0 = 202 ∧
    30 + Input.fieldCount 86 0 = 204 ∧ 30 + Input.fieldCount 87 0 = 206 ∧
    30 + Input.fieldCount 112 0 = 256 ∧ 30 + Input.fieldCount 113 0 = 258 := by decide

theorem zero_control {B : Basis m 0} {t : Fin m → ℚ}
    (h : Public P z c B t mainArm smallArm k) : z.mem 256 = 1 := by
  obtain ⟨_, _, _, _, path⟩ := h.stages
  obtain ⟨u, _, _, _, _, _, value, routed⟩ := path.dispatch.stages
  have clear : Branch.Checked Branch.clearFlag u.mem (u.mem.update 30 0) 1 :=
    Branch.Checked.atom (.const r[30] 0) (by simp [Named.Op.lower]) ⟨rfl, trivial⟩
  have check : Branch.Checked Branch.branchText u.mem ((u.mem.update 30 0).update 256 1) 4 :=
    Branch.Checked.no (r := r[200]) rfl (by change ¬0 < u.mem 200; rw [value.rank]; decide) clear
  rw [← (check.agrees routed.trace.steps).2]
  simp

/-- No hypothesis about either schedule literal at rank zero. -/
theorem zero_run (c : Schedule) (B : Basis m 0) (t : Fin m → ℚ) :
    ∃ k z v, Finished (fixed c) c B t k z v ∧ z.pc = 178 ∧ z.mem 200 = 0 ∧
      z.mem 256 = 1 ∧ v.pc = 192 ∧ v.mem 210 = 0 ∧
      CVPBase.RAM.Relocate.Saved (cvpBits B t) v.mem := by
  obtain ⟨k, z, v, h⟩ := fixed_placed B t (by omega)
    (LinftySVP.Algorithm.Structured.At.self (fixed c))
  have pc : z.pc = armPC 0 smallArm (Regime.main c 0) := h.entry.pc
  have off := (Branch.test_zero c).2.2
  rw [off] at pc
  refine ⟨k, z, v, h, pc, h.entry.ready.rank, zero_control h.entry, h.arm.pc, ?_,
    h.saved (.inr rfl)⟩
  rw [h.pointers.width, initialWidth, off]
  rfl

/-- The two dimensions are moved even with no rational coefficients. -/
theorem empty_run (B : Basis 0 0) (t : Fin 0 → ℚ) :
    let c : Schedule := ⟨0, 0⟩
    ∃ k z v, Finished (fixed c) c B t k z v ∧ z.pc = 178 ∧ z.mem 205 = 4 ∧
      v.mem 203 = 390 ∧ v.mem 207 = 2 ∧ v.mem 390 = 0 ∧ v.mem 391 = 0 ∧
      v.mem 208 = 392 ∧ v.mem 209 = 392 ∧ v.mem 206 = 392 ∧ Guest.Clean 392 v.mem := by
  intro c
  obtain ⟨k, z, v, h, pc, _⟩ := zero_run c B t
  have len : (cvpBits B t).length = 4 := Wire.cvpBits_zero_rows_length B t
  obtain ⟨rows, rank⟩ := high_header h.ready.table
  rw [len] at rows rank
  have clean := h.ready.clean
  rw [len] at clean
  exact ⟨k, z, v, h, pc, by rw [h.entry.ready.length, len]; rfl, by rw [h.ready.base, len]; rfl,
    h.ready.count, rows, rank, by rw [h.pointers.matrix, len]; rfl,
    by rw [h.pointers.target, len]; rfl, by rw [h.ready.firstFree, len]; rfl, clean⟩

private theorem negative_pair {u : Memory} {p : ℕ} (h : Input.PairAt u p (-7/3)) :
    u p = -7 ∧ u (p+1) = 3 := by
  rw [h.1, h.2]
  norm_num

/-- The old buffer really overlaps all six advertised registers and 256.
All four pairs survive at the physical high addresses, including the word
whose old address is overwritten by the rank-zero control transfer. -/
theorem long_collision (c : Schedule) (B : Basis 113 0) :
    let t : Fin 113 → ℚ := fun _ => -7/3
    let p := a (cvpBits B t).length
    ∃ k z v j x y, Finished (fixed c) c B t k z v ∧
      Stages (fixed c) (init (loadBits (cvpBits B t))) x y z c B t mainArm smallArm j ∧
      k = j + tailTicks c 0 228 ∧
      (∀ i ≤ moveTicks 228, ∀ u ∈ (run (fixed c) i x).support,
        u.mem 200 = -7 ∧ u.mem 201 = 3 ∧ u.mem 204 = -7 ∧ u.mem 205 = 3 ∧ u.mem 256 = -7) ∧
      z.mem 200 = 0 ∧ z.mem 201 = ↑c.q ∧ z.mem 204 = 113 ∧ z.mem 256 = 1 ∧
      v.mem (p+170) = -7 ∧ v.mem (p+171) = 3 ∧ v.mem (p+172) = -7 ∧ v.mem (p+173) = 3 ∧
      v.mem (p+174) = -7 ∧ v.mem (p+175) = 3 ∧ v.mem (p+226) = -7 ∧ v.mem (p+227) = 3 ∧
      Guest.Clean (p+228) v.mem := by
  intro t p
  obtain ⟨k, z, v, h, _, rank, control, _⟩ := zero_run c B t
  obtain ⟨j, x, y, clock, path⟩ := h.entry.stages
  have count : (Input.fields B t).length = 228 := Input.fields_length B t
  rw [count] at clock
  have pair (r : Fin 113) : Input.PairAt v.mem (p+2+2*r.val) (-7/3) := by
    have hr := h.ready.target_pair r
    rw [h.ready.base, Int.toNat_natCast] at hr
    exact hr
  have n84 := negative_pair (pair 84)
  have n85 := negative_pair (pair 85)
  have n86 := negative_pair (pair 86)
  have n112 := negative_pair (pair 112)
  rw [Nat.add_assoc, show 2 + 2*(84 : Fin 113).val = 170 by decide] at n84
  rw [Nat.add_assoc, show 2 + 2*(85 : Fin 113).val = 172 by decide] at n85
  rw [Nat.add_assoc, show 2 + 2*(86 : Fin 113).val = 174 by decide] at n86
  rw [Nat.add_assoc, show 2 + 2*(112 : Fin 113).val = 226 by decide] at n112
  refine ⟨k, z, v, j, x, y, h, path, clock, ?_, rank, h.entry.ready.divisor,
    h.entry.ready.rows, control, n84.1, n84.2, n85.1, n85.2, n86.1, n86.2,
    n112.1, n112.2, h.ready.clean⟩
  intro i early u hu
  rw [← count] at early
  have far := (beyond (cvpBits B t).length).1
  have keep (r : ℕ) (lo : 30 ≤ r) (hi : r ≤ 256) :=
    path.move.protected early hu r lo (by omega)
  have p84 := negative_pair (path.original.target_pair 84)
  have p86 := negative_pair (path.original.target_pair 86)
  have p112 := negative_pair (path.original.target_pair 112)
  exact ⟨(keep 200 (by decide) (by decide)).trans p84.1,
    (keep 201 (by decide) (by decide)).trans p84.2, (keep 204 (by decide) (by decide)).trans p86.1,
    (keep 205 (by decide) (by decide)).trans p86.2, (keep 256 (by decide) le_rfl).trans p112.1⟩

/-- The same image handles a positive-rank matrix spanning the control cell.
The three tested addresses now contain matrix entries, before target data. -/
theorem matrix_collision (B : Basis 11 11) (t : Fin 11 → ℚ) (qmin : 100000 ≤ c.q) :
    ∃ k z v, Finished (fixed c) c B t k z v ∧ z.pc = 178 ∧
      Input.PairAt v.mem ((v.mem 203).toNat + 170) (B 7 7) ∧
      Input.PairAt v.mem ((v.mem 203).toNat + 174) (B 7 9) ∧
      Input.PairAt v.mem ((v.mem 203).toNat + 226) (B 10 2) := by
  obtain ⟨k, z, v, h⟩ := fixed_placed B t (fun _ => qmin)
    (LinftySVP.Algorithm.Structured.At.self (fixed c))
  have flag : Regime.main c 11 = false := by simp [Regime.main, show Regime.logarithm 11 = 5 by decide]
  have pc := h.entry.pc
  rw [flag] at pc
  exact ⟨k, z, v, h, pc, h.ready.basis_pair 7 7, h.ready.basis_pair 7 9, h.ready.basis_pair 10 2⟩

/-- Two adjacent schedule divisors at the same rank switch the physical PC.
No large matrix needs to be evaluated by the kernel. -/
theorem large_boundary (B : Basis m (2^128)) (t : Fin m → ℚ) (qmin : 100000 ≤ c.q) :
    ∃ k z v, Finished (fixed c) c B t k z v ∧
      (z.pc = 186 ↔ c.q ≤ 639999117340261071) ∧
      (z.pc = 178 ↔ 639999117340261071 < c.q) ∧
      z.mem 31 = 129 ∧ z.mem 33 = 6646149144 ∧
      (z.pc = 186 → v.mem 210 = ↑((2^128 : ℕ)/10)) := by
  obtain ⟨k, z, v, h⟩ := fixed_placed B t (fun _ => qmin)
    (LinftySVP.Algorithm.Structured.At.self (fixed c))
  have pc : z.pc = if Regime.main c (2^128) then 186 else 178 := h.entry.pc
  have flag := Branch.large_iff qmin
  have vals := h.entry.ready.branch.positive (by decide)
  refine ⟨k, z, v, h, ?_, ?_, vals.log, vals.level, ?_⟩
  · simp only [pc, flag]; split <;> omega
  · simp only [pc, flag]; split <;> omega
  · intro on
    have pass : Regime.main c (2^128) = true := by
      split at pc
      · assumption
      · omega
    rw [h.pointers.width, initialWidth, ite_eq_left pass]
    rfl

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.collision_edges
#print axioms CVPRelease.SafeStart.zero_run
#print axioms CVPRelease.SafeStart.empty_run
#print axioms CVPRelease.SafeStart.long_collision
#print axioms CVPRelease.SafeStart.matrix_collision
#print axioms CVPRelease.SafeStart.large_boundary
