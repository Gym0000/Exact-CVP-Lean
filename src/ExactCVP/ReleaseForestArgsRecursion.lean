import ExactCVP.ReleaseForestArgsCalls

/-! Empty readers, terminal calls and the actual recursive continuation. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVP CVP.IntegerAveraging

variable {p l n f i : ℕ} {m : Mem} {M : Type → Type} [Monad M]
  (supply : RecPlan.SupplyBits M)

private def EmptyReader (p l : ℕ) (factory : AuxReader.Factory p l) : Prop :=
  ∀ (A : Spec.Basis p l) (k : ℕ) (hk : k ≤ l) (y : Fin p → ℚ) (v : ℚ) (n i J : ℕ),
    let r := factory A k hk y v n i J []
    r.bits = 0 ∧ ∀ b, r.sample b = 0

/-- An empty child takes zero payload bits. All routing bits are still present. -/
theorem empty_reader (A : Spec.Basis p l) (k : ℕ) (hk : k ≤ l) (y : Fin p → ℚ)
    (v : ℚ) (n i J : ℕ) :
    let r := AuxReader.erase p l A k hk y v n i J []
    r.bits = 0 ∧ ∀ b, r.sample b = 0 := by
  have transport {s t : ℕ} (e : s = t) (g : AuxReader.Factory p s) (ok : EmptyReader p s g) :
      EmptyReader p t (Eq.mp (congrArg (AuxReader.Factory p) e) g) := by
    subst t
    exact ok
  have raw : EmptyReader p (15*0+l) (AuxReader.raw p l) := by
    intro C j hj z q n' i' J'
    obtain ⟨len, mark⟩ := SeriesRows.empty C hj z q n' i' J'
    exact ⟨len, mark (RationalReader.blanks 0 l)⟩
  exact transport (Nat.zero_add l) _ raw A k hk y v n i J

theorem empty_rank (h : Live (emitArgs n 0 i f) m) :
    m 100 = 0 ∧ m 101 = 0 ∧ m 113 = f ∧ m 117 = 0 ∧ m 118 = f ∧
      0 < m 119 ∧ matrixSize m = 0 ∧
      (emitArgs n 0 i f).markEnd = f ∧
      (∀ xs : List (Vec 0), rowWords xs = []) := by
  have fr : (emitArgs n 0 i f).frontier = f :=
    (Args.frontier_eq_base _).mpr rfl
  refine ⟨h.split, h.suffix, by rw [h.free, fr], h.used, h.base, h.toHeader.positive.1,
    h.toHeader.matrix_eq.trans rfl, ?_, ?_⟩
  · rw [Args.markEnd, Args.markBase, fr]
    simp [Args.matrixCells, emitArgs]
  · intro xs
    exact List.length_eq_zero_iff.mp (by rw [rowWords_length, Nat.mul_zero])

/-- The actual rank-zero recursive driver is terminal and draws no tape.
The standalone table initializer is nevertheless valid in rank zero. -/
theorem terminal_empty (A : Spec.Basis p 0) (y : Fin p → ℚ) (q : ℚ) (n b : ℕ) :
    RecPlan.build supply n b A y q = pure [fun _ => 0] := by
  rw [RecPlan.build, RecPlan.grow, (Projector.step_empty A q n).2]

/-- The arguments used after a nonterminal move. This search uses the new
variance and the projected columns, retaining the original rank budget. -/
def nextArgs (A : Spec.Basis p l) (q u : ℚ) (n f : ℕ) :=
  let k := (Projector.step A q n).cut.val
  let B := Projector.image A k
  emitArgs n (l-k) (Projector.step B u n).index f

theorem next_valid (A : Spec.Basis p l) (q u : ℚ) (hn : 0 < n) :
    (nextArgs A q u n f).Valid := emit_valid hn

/-- At a zero cut both the ambient data and the column count stay unchanged.
The mode and repetition formula are still those of an auxiliary call. -/
theorem first_zero_cut (A : Spec.Basis p l) (y : Fin p → ℚ) (q : ℚ)
    (cut : (Projector.step A q n).cut.val = 0) (hl : 0 < l) (f : ℕ) :
    ∃ u, (Projector.step A q n).variance = some u ∧
      nextArgs A q u n f = emitArgs n l (Projector.step A u n).index f ∧
      RationalChart.projectOff A (Projector.step A q n).cut.val y = y ∧
      (nextArgs A q u n f).reps = Cover.repetitions l (Regime.pad n) (6+Regime.logarithm n) := by
  cases move : (Projector.step A q n).variance with
  | none =>
    have eq := (Projector.step_none_iff A q n).mp move
    omega
  | some u =>
    have eq : nextArgs A q u n f = emitArgs n l (Projector.step A u n).index f := by
      dsimp only [nextArgs]
      rw [cut, Projector.image_zero]
      rfl
    exact ⟨u, rfl, eq, by rw [cut, Projector.projectOff_zero], by rw [eq, emit_reps]⟩

/-- A concrete continuation of the auxiliary computation after its child
returns. It is a functional interpretation of the next pass. -/
def emitFrom (m : ℕ → ℤ) (A : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ) (n : ℕ)
    (child : List (Vec (l-(Projector.step A v n).cut.val))) :=
  let z := Projector.step A v n
  let reader := AuxReader.erase p l A z.cut.val (Nat.le_of_lt_succ z.cut.isLt) y v n
    z.index ((m 102).toNat+1) child
  let order := TableRows.standardOrder l
  fromHeader supply m (fun q i => q (order.invFun i)) order.toFun (fun _ => reader.sample)
    (TableRows.select (TableRows.score A y) (TableRows.margin n target))

/-- The actual recursive bind reads the initialized header at every internal
level. There is no condition that the current rank be strictly smaller. -/
theorem grow_step (A : Spec.Basis p l) (y : Fin p → ℚ) (q u : ℚ)
    (move : (Projector.step A q n).variance = some u)
    (h : Live (nextArgs A q u n f) m) (fuel : ℕ) :
    let z := Projector.step A q n
    let C := Projector.image A z.cut.val
    let t := RationalChart.projectOff A z.cut.val y
    let b := 6+Regime.logarithm n
    RecPlan.grow supply n b (fuel+1) A y q =
      (RecPlan.grow supply n b fuel C t u >>= emitFrom supply m C t u (Pick.qSq q n z.index) n) := by
  intro z C t b
  have eq : RecPlan.emit supply C t u (Pick.qSq q n z.index) n b =
      emitFrom supply m C t u (Pick.qSq q n z.index) n := by
    funext child
    exact auxiliary_emit supply C t u _ h child
  rw [RecPlan.grow, move]
  exact congrArg (fun g => RecPlan.grow supply n b fuel C t u >>= g) eq

end CVPRelease.ForestArgs
