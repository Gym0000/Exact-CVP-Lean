import ExactCVP.ReleaseClipRAMPower

/-! # Entry layout, disjoint slices and reusable setup -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}

/-- Independently placed high buffers, with exclusive ends. -/
structure Layout (W : Window) (p q r m n : ℕ) : Prop extends ScoreRAM.Layout W p q r m n where
  xq : Disjoint (rg p (m*n)) (rg q m)
  xr : Disjoint (rg p (m*n)) (rg r n)
  qr : Disjoint (rg q m) (rg r n)

structure Args (p q r m n u : ℕ) (e : ℤ) (s : Memory) : Prop
    extends ScoreRAM.Args p q r m n s where
  scale : s 217 = e
  exponent : s 218 = (u : ℤ)

structure Input (p q r u : ℕ) (e : ℤ) (X : IntTable m n) (z : Spec.Coeff n)
    (s : Memory) : Prop where
  args : Args p q r m n u e s
  matrix : TableAt s p X
  coeff : RowAt s r z

/-- Sufficient for another score and clip with the same radius. -/
structure Initialized (q m u : ℕ) (e : ℤ) (s : Memory) : Prop where
  target : RowAt s q (0 : Fin m → ℤ)
  limit : s 221 = threshold e u

theorem Layout.preserved (lay : Layout W p q r m n) (fr : SameOutside (writes q r m n) s y) :
    (∀ a, 210 ≤ a → a < 220 → y a = s a) ∧ (∀ a ∈ rg p (m*n), y a = s a) := by
  have := lay.vHigh
  have := lay.zHigh
  refine ⟨fun a lo hi => fr _ (by rw [mem_writes]; omega), ?_⟩
  intro a ha
  have := lay.xHigh
  have := mem_rg.mp ha
  have xq := Finset.disjoint_left.mp lay.xq ha
  have xr := Finset.disjoint_left.mp lay.xr ha
  rw [mem_rg] at xq xr
  exact fr _ (by rw [mem_writes]; omega)

theorem Args.keep (h : Args p q r m n u e s) (lay : Layout W p q r m n)
    (fr : SameOutside (writes q r m n) s y) : Args p q r m n u e y := by
  have eq := (lay.preserved fr).1
  exact ⟨⟨(eq 210 (by decide) (by decide)).trans h.rows,
    (eq 211 (by decide) (by decide)).trans h.cols,
    (eq 212 (by decide) (by decide)).trans h.matrix,
    (eq 213 (by decide) (by decide)).trans h.target,
    (eq 214 (by decide) (by decide)).trans h.coeff⟩,
    (eq 217 (by decide) (by decide)).trans h.scale,
    (eq 218 (by decide) (by decide)).trans h.exponent⟩

theorem Input.matrix_kept (h : Input p q r u e X z s) (lay : Layout W p q r m n)
    (fr : SameOutside (writes q r m n) s y) : TableAt y p X :=
  fun i j => ((lay.preserved fr).2 _ (Edge.row_mem p i j)).trans (h.matrix i j)

theorem Input.setup (h : Input p q r u e X z s) (lay : Layout W p q r m n)
    (fr : SameOutside (setupWrites q m) s y) : Input p q r u e X z y := by
  have sub : setupWrites q m ⊆ writes q r m n := Finset.subset_union_left
  refine ⟨h.args.keep lay (fr.mono sub), h.matrix_kept lay (fr.mono sub), ?_⟩
  intro i
  have := lay.zHigh
  have sep := Finset.disjoint_right.mp lay.qr
    (show r+i.val ∈ rg r n from mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  rw [mem_rg] at sep
  exact (fr _ (by rw [mem_setup]; omega)).trans (h.coeff i)

theorem Initialized.keep (h : Initialized q m u e s) (high : 258 ≤ q) (zr : 258 ≤ r)
    (sep : Disjoint (rg q m) (rg r n)) (fr : SameOutside (applyWrites r n) s y) :
    Initialized q m u e y := by
  refine ⟨?_, (fr 221 (by rw [mem_apply]; omega)).trans h.limit⟩
  intro i
  have no := Finset.disjoint_left.mp sep
    (show q+i.val ∈ rg q m from mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  rw [mem_rg] at no
  exact (fr _ (by rw [mem_apply]; omega)).trans (h.target i)

def setupLog (q m u : ℕ) : Log := zeroLog q m ++ (powerLog u ++ [none,none])

/-- No premise mentions the old target words or scratch values. -/
theorem setup_exact (high : 258 ≤ q) (last : q+m ≤ W.hi)
    (rows : s 210 = (m : ℤ)) (target : s 213 = (q : ℤ))
    (scale : s 217 = e) (arg : s 218 = (u : ℤ)) (he : bits e ≤ w)
    (wide : 2*(w+(u+1)) ≤ (W.env 0).width) :
    ∃ a, Traced W setupText s a (setupTicks m u) (setupWrites q m) (setupLog q m u) ∧
      Initialized q m u e a := by
  obtain ⟨a, fill, zeros⟩ := zero_exact (len := 210) (dest := 213) high last
    (by decide) (by decide) rows target
  have scale' := (fill.frame 217 (by rw [mem_zero]; omega)).trans scale
  have arg' := (fill.frame 218 (by rw [mem_zero]; omega)).trans arg
  obtain ⟨b, power, limit⟩ := threshold_exact (by omega) arg' scale' he wide
  refine ⟨b, (fill.enlarge Finset.subset_union_left).seq (power.enlarge Finset.subset_union_right),
    ?_, limit⟩
  intro i
  exact (power.frame _ (by simp only [powerWrites, Finset.mem_insert, Finset.mem_singleton]
                           omega)).trans (zeros i)

theorem setup_run (high : 258 ≤ q) (last : q+m ≤ W.hi)
    (rows : s 210 = (m : ℤ)) (target : s 213 = (q : ℤ))
    (scale : s 217 = e) (arg : s 218 = (u : ℤ)) (he : bits e ≤ w)
    (wide : 2*(w+(u+1)) ≤ (W.env 0).width) :
    Runs W setupText s (setupTicks m u) (setupWrites q m) (Initialized q m u e) := by
  obtain ⟨_, path, result⟩ := setup_exact high last rows target scale arg he wide
  exact path.runs result

#print axioms setup_run
#print axioms Layout.preserved
#print axioms Args.keep
#print axioms Input.matrix_kept
#print axioms Input.setup
#print axioms Initialized.keep
#print axioms setup_exact

end CVPRelease.ClipRAM
