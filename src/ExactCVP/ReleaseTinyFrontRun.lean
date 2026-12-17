import ExactCVP.ReleaseTinyFrontCache

/-! # Exact paths and compositional judgments for the whole front end -/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {s u v : Memory}

/-- No location in the old high memory or in the returned free suffix
is ever a write target. The cache setup also writes 244 and 245. -/
theorem write_range {j : ℕ} (pos : 0 < n) (hj : j ∈ writes a m n) :
    j < 240 ∨ (244 ≤ j ∧ j ≤ 247) ∨ j = 250 ∨ j = 251 ∨ j = 256 ∨
    (a.free ≤ j ∧ j < d a m n) := by
  have le : a.free ≤ ProjectRows.frontier a m n 0 := free_le ..
  have endCut := ProjectRows.cut_end a m pos
  have leq : a.free ≤ ProjectRows.q a m n 0 := by rw [ProjectRows.q_eq a m pos.le]; omega
  have last : ProjectRows.frontier a m n 0 ≤ RawCache.dest (f a m n) m n := f_le ..
  change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (a.free ≤ j ∧ j < RawCache.dest (f a m n) m n)
  simp only [writes, prepareWrites, rowsWrites, Finset.mem_union, resetWrites, rawWrites,
    checkWrites, Finset.mem_insert, Finset.mem_singleton, ProjectRows.mem_writes,
    RawCache.mem_writes, AdjCheck.mem_writes] at hj
  unfold f at hj last ⊢
  omega

structure Preserved (a : Bases) (m n : ℕ) (s u : Memory) : Prop where
  header : ∀ j, 240 ≤ j → j ≤ 255 → (j ≤ 243 ∨ 248 ≤ j) → j ≠ 250 → j ≠ 251 → u j = s j
  high : ∀ j, 257 ≤ j → j < a.free → u j = s j
  tail : ∀ j, d a m n ≤ j → u j = s j
  clean : Guest.Clean (d a m n) u

theorem preserve (lay : Layout L m n a) (pos : 0 < n) (unused : Guest.Clean a.free s)
    (fr : SameOutside (writes a m n) s u) : Preserved a m n s u := by
  have low := ProjectRows.free_high lay
  have top := (free_le a m n).trans (f_le ..)
  have tail (i : ℕ) (hi : d a m n ≤ i) : u i = s i :=
    fr _ (fun hj => by have := write_range pos hj; omega)
  exact ⟨fun _ _ _ _ _ _ => fr _ (fun hj => by have := write_range pos hj; omega),
    fun _ _ _ => fr _ (fun hj => by have := write_range pos hj; omega), tail,
    fun j hj => (tail j hj).trans (unused j (top.trans hj))⟩

/-- The two pointer copies in the cache setup preserve their values too. -/
structure Protected (a : Bases) (m n : ℕ) (s u : Memory) : Prop extends Preserved a m n s u where
  columns : u 244 = s 244
  change : u 245 = s 245

theorem Protected.same (p : Protected a m n s u) (j : ℕ) (lo : 240 ≤ j) (hi : j ≤ 255)
    (h₁ : j ≠ 246) (h₂ : j ≠ 247) (h₃ : j ≠ 250) (h₄ : j ≠ 251) : u j = s j := by
  by_cases hx : j = 244
  · subst j
    exact p.columns
  by_cases ht : j = 245
  · subst j
    exact p.change
  exact p.header _ lo hi (by omega) h₃ h₄

theorem Preserved.packed (p : Preserved a m n s u) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) : GramRAM.Packed u a.cols X y := by
  intro j hj i
  have last := ProjectRows.original_end lay
  rw [Nat.succ_mul] at last
  have := Nat.mul_le_mul_right m hj
  have := lay.colsHigh
  exact (p.high _ (by omega) (by omega)).trans (data j hj i)

/-- All information required to resume from the start of the check. -/
structure Prepared (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (w : ℕ)
    (s b r z g u : Memory) : Prop where
  copy : Copy a X y D w s b r z
  cache : ExactRun (window a m n w) RawCache.text z g (RawCache.ticks m n)
    (RawCache.writes (f a m n) m n)
  built : RawCache.Output a.cols a.change (f a m n) D X y w z g
  adapter : ExactRun (window a m n w) (block checkOps) g u 6 checkWrites
  ready : Ready a X y D w u

theorem Prepared.path {b r z g : Memory} (p : Prepared a X y D w s b r z g u) :
    ExactRun (window a m n w) prepareText s u (prepareTicks m n) (prepareWrites a m n) :=
  join (join p.copy.path p.cache) p.adapter

theorem prepare (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (unused : Guest.Clean a.free s)
    (pos : 0 < n) (dim : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (den : bits D ≤ w) :
    ∃ b r z g u, Prepared a X y D w s b r z g u := by
  have ind := rep.independent full
  obtain ⟨b, r, z, copy⟩ := rows_exact header lay data unused pos dim ind small den
  obtain ⟨g, cache, built⟩ := RawCache.execute copy.result.input ind small rep.pos den
  have fresh := resident lay pos copy.result built cache.frame
  obtain ⟨u, adapter, ready⟩ := check_exact lay pos fresh
  exact ⟨b, r, z, g, u, copy, cache, built, adapter, ready⟩

theorem prepare_runs (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (unused : Guest.Clean a.free s)
    (pos : 0 < n) (dim : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (den : bits D ≤ w) :
    Runs (window a m n w) prepareText s (prepareTicks m n) (prepareWrites a m n)
      (fun u => Ready a X y D w u ∧ Backsolve.Target (coefficients u n) (rhs u n) A t) ∧
    PrefixIn prepareText s (prepareTicks m n) (prepareWrites a m n) := by
  obtain ⟨_, _, _, _, _, p⟩ := prepare header lay data unused pos dim rep full small den
  exact ⟨p.path.runs ⟨p.ready, p.ready.backsolve rep full⟩, p.path.writes⟩

/-- The row copy, Gram buffer, cache, decision bit, target interpretation
and frame refer to a single physical memory. -/
structure Output (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (w : ℕ)
    (A : Spec.Basis m n) (t : Fin m → ℚ) (s v : Memory) : Prop extends Ready a X y D w v where
  check : AdjCheck.Output (h a m n) (GramRebase.cache D X y) A v
  backsolve : Backsolve.Target (coefficients v n) (rhs v n) A t
  raw : Backsolve.Target (RawCache.coefficients v n) (RawCache.rhs v n) A t
  frame : Protected a m n s v
  locations : Regions a m n
  positive : 0 < w

theorem output (header : Header c L m n D a n s) (lay : Layout L m n a)
    (unused : Guest.Clean a.free s)
    (pos : 0 < n) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (den : bits D ≤ w)
    (ready : Ready a X y D w u) (done : AdjCheck.Output (h a m n) (GramRebase.cache D X y) A v)
    (fr : SameOutside AdjCheck.writes u v) (whole : SameOutside (writes a m n) s v) :
    Output a X y D w A t s v := by
  have r := ready.keep lay pos fr
  exact ⟨r, done, r.backsolve rep full, r.raw_backsolve rep full,
    ⟨preserve lay pos unused whole, r.cols.trans header.cols.symm, r.change.trans header.change.symm⟩,
    regions lay pos, width_pos rep den⟩

theorem execute (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (unused : Guest.Clean a.free s)
    (pos : 0 < n) (dim : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (den : bits D ≤ w) :
    ∃ v, ExactRun (window a m n w) text s v (ticks m n) (writes a m n) ∧
      Output a X y D w A t s v := by
  obtain ⟨_, _, _, _, _, p⟩ := prepare header lay data unused pos dim rep full small den
  obtain ⟨v, test, done⟩ := AdjCheck.checked_exact rep full (check_layout lay pos w)
    p.ready.toResident.streams p.ready.input
  have whole := join p.path test
  exact ⟨v, whole, output header lay unused pos rep full den p.ready done test.frame whole.frame⟩

theorem runs (header : Header c L m n D a n s) (lay : Layout L m n a)
    (data : GramRAM.Packed s a.cols X y) (unused : Guest.Clean a.free s)
    (pos : 0 < n) (dim : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (den : bits D ≤ w) :
    Runs (window a m n w) text s (ticks m n) (writes a m n) (Output a X y D w A t s) ∧
    PrefixIn text s (ticks m n) (writes a m n) := by
  obtain ⟨_, path, out⟩ := execute header lay data unused pos dim rep full small den
  exact ⟨path.runs out, path.writes⟩

#print axioms write_range
#print axioms Protected.same
#print axioms Preserved.packed
#print axioms prepare
#print axioms prepare_runs
#print axioms output
#print axioms execute
#print axioms runs
end CVPRelease.TinyFront
