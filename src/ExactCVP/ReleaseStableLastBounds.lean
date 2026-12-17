import ExactCVP.ReleaseStableLastProgram

/-!
# Width, placement and instruction bounds

The packed in-place passes need room for two ID digits and the binary
place reaches 2^b. The remaining values are bounded by addresses or keys.
The full program has the same write set as sortDistinct.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.StableLast

variable {w : Window} {u src ids out b : ℕ} {f : Fin u → ℕ} {m : Memory}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- Sufficient total data width, compared with the width of the window
envelope at zero. This also covers u = 0 and b = 0. -/
def wordBits (u b : ℕ) := max (b+1) (2*(if u = 0 then 0 else u.log2+1))

theorem wordBits_eq_size (u b : ℕ) : wordBits u b = max (b+1) (2*u.size) := by
  have eq : (if u = 0 then 0 else u.log2+1) = u.size := by
    by_cases h : u = 0
    · simp [h]
    rw [ite_eq_right h]
    exact le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h)) (Nat.size_le.mpr Nat.lt_log2_self)
  rw [wordBits, eq]

theorem wordBits_pair (width : wordBits u b ≤ (w.env 0).width) : Radix.PairFits w u := by
  have digits : u.size + u.size ≤ (w.env 0).width := by
    rw [wordBits_eq_size] at width
    omega
  calc
    u*u ≤ 2^u.size * 2^u.size := Nat.mul_le_mul (Nat.lt_size_self u).le (Nat.lt_size_self u).le
    _ = 2^(u.size+u.size) := (pow_add ..).symm
    _ ≤ 2^(w.env 0).width := Nat.pow_le_pow_right (by decide) digits

/-- Spatial and width assumptions only. All three ranges may be placed
in any order above the register bank and compiler control cell. -/
structure Layout (w : Window) (src ids out u b : ℕ) : Prop where
  table : Area w src u
  buffers : Buffers w ids out u
  workSep : apart src u ids u
  destSep : apart src u out u
  width : wordBits u b ≤ (w.env 0).width

theorem Layout.radix (lay : Layout w src ids out u b) :
    Radix.Layout w src ids u b b := by
  have width := lay.width
  unfold wordBits at width
  exact ⟨lay.table.high, lay.buffers.work.high, lay.workSep, lay.table.bound,
    lay.buffers.work.bound, by omega, by omega⟩

theorem Layout.fresh (lay : Layout w src ids out u b) : Distinct.Fresh w src ids out u :=
  ⟨lay.buffers.dest.high, lay.buffers.dest.bound, lay.destSep, lay.buffers.sep⟩

/-- Example placement using exactly three consecutive u-word areas,
including the input table. Empty ranges may coincide at the endpoint. -/
theorem Layout.adjacent (high : 256 < src) (fit : src+3*u ≤ w.hi)
    (width : wordBits u b ≤ (w.env 0).width) : Layout w src (src+u) (src+2*u) u b := by
  refine ⟨⟨high, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    Or.inl (by omega)⟩, Or.inl le_rfl, Or.inl (by omega), width⟩

/-- A single sufficient width bound discharges both sort constraints. -/
theorem stableLast_run_width (lay : Layout w src ids out u b) (bound : ∀ i, f i < 2^b)
    (input : Input m src ids out b f) :
    Runs w stableLast m (ticks u b) (Distinct.sortDistinctWrites ids out u)
      (Result m src ids out b f) :=
  stableLast_run lay.radix lay.fresh bound (wordBits_pair lay.width) input

/-- The actual write prefix and machine-time bound in an arbitrary caller.
The instruction bound is independent of the placement and of the initial
contents of both work arrays. Span also supplies the execution law and
the address and operand bounds at every intermediate instruction. -/
theorem stableLast_placed (lay : Layout w src ids out u b) (bound : ∀ i, f i < 2^b)
    {start : State} (input : Input start.mem src ids out b f)
    {prog : Program} (live : start.halted = false)
    (placed : At prog start.pc (fragment ctl (lowered stableLast) start.pc))
    {L : ℕ} (limit : start.pc+(lowered stableLast).size ≤ L) :
    ∃ z : State, ∃ k : ℕ, k ≤ ticks u b ∧ z.pc = start.pc+(lowered stableLast).size ∧
      z.halted = false ∧ Result start.mem src ids out b f z.mem ∧
      SameOutside (Distinct.sortDistinctWrites ids out u) start.mem z.mem ∧
      PrefixIn stableLast start.mem k (Distinct.sortDistinctWrites ids out u) ∧
      WritePrefix prog start k (Distinct.sortDistinctWrites ids out u) ∧
      Span w L prog start z k ∧ z.time ≤ start.time + w.unit L * ticks u b := by
  obtain ⟨v, k, steps, hk, result, fr, pre⟩ := stableLast_run_width lay bound input
  obtain ⟨z, mem, pc, running, path⟩ := steps start rfl
  have span := path prog live placed L limit
  refine ⟨z, k, hk, pc, running live, mem.symm ▸ result, mem.symm ▸ fr,
    pre, pre prog start rfl live placed, span, ?_⟩
  exact span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)

end CVPRelease.StableLast
