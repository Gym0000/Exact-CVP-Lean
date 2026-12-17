import ExactCVP.ReleaseRectKeepBoundary

/-! # Boundary returns, both deterministic and with the complete ZWT image -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
namespace Boundary
open RectSetup.Boundary (bases cleared data rows shift words signed flat emptyImages zeros
  repeated flatState flatRaw)
open RecoverRows.Boundary (caller)
open LinftySVP.Algorithm (init_wellFormed run_add)

theorem roundtrip (old : ℕ → ℤ) :
    let s := caller 285 (words old)
    ∃ z, run (embed test) 513 s = PMF.pure z ∧ z.pc = 519 ∧ z.halted = false ∧
      (embed test)[z.pc]? = some (.const 111 (-1)) ∧
      z.mem 111 = 777 ∧ z.mem 126 = 285 ∧ z.mem 214 = 351 ∧ z.mem 351 = 6 ∧
      z.mem 210 = 1 ∧ z.mem 211 = 1 ∧ z.mem 212 = 1 ∧ z.mem 213 = 0 ∧
      z.mem 257 = old 257 ∧ z.mem 134 = old 134 ∧ z.mem 135 = old 135 ∧
      z.mem 199 = old 199 ∧ (∀ j, 134 ≤ j → j < 200 → z.mem j = s.mem j) ∧
      ∀ k, run (embed test) (513+k) s = run (embed test) k z := by
  intro s
  obtain ⟨v, path, pc, live, bad, header, row, gap, cells, pl⟩ := before_reload old
  have fit : ReportFits (window 285 1 (width s.mem)) v.mem := by
    have small : 1 ≤ ((window 285 1 (width s.mem)).env 0).width := Writer.word_one _
    constructor
    · rw [bad.flag]
      exact small
    · rw [bad.selected.x]
      exact small
    · rw [bad.selected.y]
      exact small
    · rw [bad.selected.z]
      exact Nat.zero_le _
  obtain ⟨z, ret⟩ := leave_placed (F := 285) (by decide) header fit cells live pl
  have run_eq : run (embed test) 513 s = PMF.pure z := join path ret.path.run_eq
  have endPC : z.pc = 519 := by rw [ret.path.pc, pc]
  have fetch := next test
  rw [test_length] at fetch
  have out := ret.out.reported
  refine ⟨z, run_eq, endPC, ret.path.live, by rw [endPC]; exact fetch,
    ret.frontier.trans bad.frontier, ret.out.base, ret.out.answer,
    (ret.keep _ (by decide)).trans row, out.flag.trans bad.flag, out.x.trans bad.selected.x,
    out.y.trans bad.selected.y, out.z.trans bad.selected.z,
    (ret.keep _ (by decide)).trans gap, ret.out.bank 134 le_rfl (by decide),
    ret.out.bank 135 (by decide) (by decide), ret.out.bank 199 (by decide) (by decide),
    ret.out.bank, ?_⟩
  intro k
  rw [run_add, run_eq, PMF.pure_bind]

/-- The old balance can be much wider than the heap and have either sign. -/
theorem wide_negative (k : ℕ) :
    let old := fun j : ℕ => if j = 135 then -(2^k : ℤ) else (j : ℤ)
    let s := caller 285 (words old)
    k+1 ≤ width s.mem ∧
    ∃ z, run (embed test) 513 s = PMF.pure z ∧ z.mem 135 = -(2^k : ℤ) ∧
      z.mem 199 = 199 ∧ z.mem 214 = 351 ∧ z.mem 111 = 777 := by
  intro old s
  have large := width_iff.mp (le_refl (width s.mem)) 135 (by decide) (by decide)
  obtain ⟨z, path, _, _, _, frontier, _, answer, _, _, _, _, _, _, _, bal, last, _, _⟩ :=
    roundtrip old
  have word (v : ℤ) :
      (caller 285 (words (fun j => if j = 135 then v else (j : ℤ)))).mem 135 = v := rfl
  rw [word (-(2^k))] at large
  change (-(2^k : ℤ)).natAbs.size ≤ width s.mem at large
  rw [Int.natAbs_neg, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.size_pow] at large
  exact ⟨large, z, path, bal, last, answer, frontier⟩

variable {plan : Schedule} {ρ δ : ℝ} {Z : Program} {K : ℕ} {T : ℕ → ℕ}

/-- The same origin has two different tags depending on the reply.
The distinction is still observable after the caller's 141 is restored. -/
theorem origin_tags {a b c d N : ℕ} (J : Split.IntInput a b c d) (pos : 0 < N) :
    let i := Incumbent.fallback J
    let S := J.search pos
    S.choose [none] = i ∧ S.choose [some i] = i ∧
      tag J [none] = 0 ∧ tag J [some i] = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The complete image with two distinct representative counts. In every
branch the next instruction would overwrite 111, but it has yet to run. -/
theorem signed_search (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (old : ℕ → ℤ) :
    let s := caller 285 (words old)
    let H := embed (program 2 Z)
    ∃ ν, Tagged H Z T plan K bases cleared data rows shift s ν ∧
      ∀ y ∈ ν.support, H[y.state.pc]? = some (.const 111 (-1)) ∧
        y.state.mem 135 = old 135 ∧ y.state.mem 199 = old 199 ∧ y.state.mem 257 = old 257 ∧
        y.state.mem 265 = -3 ∧ y.state.mem 284 = 8 ∧
        y.state.mem 264 = 351 ∧ y.state.mem 214 = 351 ∧ y.state.mem 351 = y.value.2 0 ∧
        352 ≤ (y.state.mem 111).toNat ∧ Guest.Clean (y.state.mem 111).toNat y.state.mem := by
  intro s H
  obtain ⟨ν, e⟩ := execute_tagged (s := s) (H := H) fit calls rate (signed old)
    rfl (init_wellFormed s.mem) (here _)
  refine ⟨ν, e, ?_⟩
  intro y hy
  have r := e.toComplete.result y hy
  have low := r.candidate.bounds
  rw [r.answer, Int.toNat_natCast] at low
  exact ⟨by rw [r.pc]; exact next _, r.bank 135 (by decide) (by decide),
    r.bank 199 (by decide) (by decide), r.gap, r.old 265 le_rfl (by decide),
    r.old 284 (by decide) (by decide), r.header.dst, r.answer, (r.stored 0).1,
    low, r.candidate.clean⟩

/-- The third count need not fit under the old frontier. With zero rank
and dimension the last spill slot is 334 and the answer starts at 335. -/
theorem zero_stride (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (old : ℕ → ℤ) (c : ℕ) (pos : 0 < c) :
    let s := flatState 0 c old
    let H := embed (program 2 Z)
    ∃ ν, Tagged H Z T plan K (flat 0 c) (emptyImages 0) (zeros 0) (repeated 0 c pos) 0 s ν ∧
      ∀ y ∈ ν.support, y.state.mem 334 = old 199 ∧ y.state.mem 214 = 335 ∧
        y.state.mem 264 = 335 ∧ y.state.mem 199 = old 199 ∧
        (y.state.mem 213).toNat < c ∧ 335 ≤ (y.state.mem 111).toNat ∧
        read 0 y.state.mem = 0 := by
  intro s H
  obtain ⟨ν, e⟩ := execute_tagged (s := s) (H := H) fit calls rate (flatRaw 0 c pos old)
    rfl (init_wellFormed s.mem) (here _)
  refine ⟨ν, e, ?_⟩
  intro y hy
  have r := e.toComplete.result y hy
  have low := r.candidate.bounds
  rw [r.answer, Int.toNat_natCast] at low
  refine ⟨r.saved 65 (by decide), r.answer, r.header.dst, r.bank 199 (by decide) (by decide),
    ?_, low, funext fun i => Fin.elim0 i⟩
  rw [r.selected.2.2, Int.toNat_natCast]
  exact y.value.1.2.2.isLt

#print axioms roundtrip
#print axioms wide_negative
#print axioms origin_tags
#print axioms signed_search
#print axioms zero_stride

end Boundary

end CVPRelease.RectKeep

