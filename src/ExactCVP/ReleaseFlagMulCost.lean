import ExactCVP.ReleaseFlagMulJoint

/-!
# Actual cost of the relocated multiplier

The length of each high input is at most d. Consequently the new
frontier is at most 3d, even when the sources overlap. Its binary
length grows by at most two. No address magnitude enters the polynomial.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

theorem basis_size : (lowered basisText).size = 72 := by decide +kernel

theorem text_size : (lowered text).size = 120 := by decide +kernel

theorem program_length (pc : ℕ) : (program pc).length = 120 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans text_size

/-- A sufficient window with no size parameters for scratch words or old outputs. -/
def window (d m n wx wu wv : ℕ) : Window :=
  ⟨258, frontier d m n, width n wx wu wv, by decide⟩

theorem window_width (d m n wx wu wv : ℕ) :
    width n wx wu wv ≤ ((window d m n wx wu wv).env 0).width := by
  simp only [window,Window.env]
  omega

/-- No free window bounds are required at this entry point. -/
theorem execute (l : Layout x a b d m n) (h : Input x a b d X y U V s)
    (hx : GramRAM.Small wx X y) (hu : FitsTable wu U) (hv : FitsTable wv V) :
    Runs (window d m n wx wu wv) text s (ticks m n) (writes d m n)
      (Result x a b d wx wu wv X y U V s) :=
  run l le_rfl h hx hu hv (window_width ..)

theorem Layout.frontier_bound (l : Layout x a b d m n) : frontier d m n ≤ 3*d := by
  have := l.xEnd
  have := l.uEnd
  unfold frontier square
  unfold square at *
  omega

theorem Layout.frontier_size (l : Layout x a b d m n) :
    (frontier d m n).size ≤ d.size + 2 := by
  rw [Nat.size_le, pow_add]
  have := Nat.lt_size_self d
  have := l.frontier_bound
  omega

/-- Account for all data addresses as well as the relocated jump targets. -/
theorem address_bound (l : Layout x a b d m n) (pc : ℕ) :
    (max (frontier d m n) (pc + (lowered text).size)).size ≤ d.size + pc.size + 2 := by
  rw [text_size]
  have code := ScalarBounds.size_add (m := pc) (n := 120) (a := d.size + pc.size)
    (Nat.le_add_left ..) ((Nat.size_le_size (show 120 ≤ d by have := l.high; omega)).trans
      (Nat.le_add_right ..))
  rcases le_total (frontier d m n) (pc+120) with le | le
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left le]
    have := l.frontier_size
    omega

/-- A polynomial upper bound for a single instruction. The last two
arguments are bit lengths of the destination base and the entry PC. -/
def price (n wx wu wv dataBits codeBits : ℕ) :=
  let A := dataBits + codeBits + 2
  1 + 3*A + (wx + wu + wv + n + A + 3)^2

/-- Total elapsed clock bound, including the loop branches and all setup. -/
def cost (m n wx wu wv dataBits codeBits : ℕ) :=
  price n wx wu wv dataBits codeBits *
    (n*(m+n)*(14*n+13) + 12*m + 18*n + 44)

theorem price_bound (l : Layout x a b d m n) (wx wu wv pc : ℕ) :
    (window d m n wx wu wv).unit (pc + (lowered text).size) ≤
      price n wx wu wv d.size pc.size := by
  let A := (max (frontier d m n) (pc + (lowered text).size)).size
  have addr : A ≤ d.size + pc.size + 2 := address_bound l pc
  have dim : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
  change 1 + 3*A + (width n wx wu wv + A + 3)^2 ≤ _
  unfold price width productWidth
  dsimp only
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem cost_bound (l : Layout x a b d m n) (wx wu wv pc : ℕ) :
    (window d m n wx wu wv).unit (pc + (lowered text).size) * ticks m n ≤
      cost m n wx wu wv d.size pc.size := by
  rw [ticks_eq]
  exact Nat.mul_le_mul_right _ (price_bound l wx wu wv pc)

/-- Arbitrary caller, clock and placement. The well-formedness condition
is used only for the optional peak bound. The clock, writes, return,
and continuation law have no such condition. -/
theorem release {P : Prog} {r : RamState}
    (l : Layout x a b d m n) (h : Input x a b d X y U V r.mem)
    (hx : GramRAM.Small wx X y) (hu : FitsTable wu U) (hv : FitsTable wv V)
    (live : r.halted = false) (here : At P r.pc (program r.pc)) :
    ∃ z k, Returned (window d m n wx wu wv) P r z text k (ticks m n) (writes d m n)
        (Result x a b d wx wu wv X y U V r.mem) ∧
      z.pc = r.pc + 120 ∧
      z.time ≤ r.time + cost m n wx wu wv d.size r.pc.size ∧
      (WellFormed r → z.peak ≤ r.peak + 2 * cost m n wx wu wv d.size r.pc.size) ∧
      ∀ j, ramRun P (k+j) r = ramRun P j z := by
  obtain ⟨z,k,ret⟩ := PivotUse.place (execute l h hx hu hv) live here
  have charge := cost_bound l wx wu wv r.pc
  refine ⟨z,k,ret,by rw [ret.placed.pc, text_size],?_,?_,?_⟩
  · exact (ret.time _ le_rfl).trans (Nat.add_le_add_left charge _)
  · intro wf
    exact (ret.peak _ le_rfl wf).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 charge) _)
  · intro j
    rw [LinftySVP.Algorithm.run_add,ret.actual,PMF.pure_bind]

#print axioms window
#print axioms cost
#print axioms program_length
#print axioms execute
#print axioms address_bound
#print axioms price_bound
#print axioms cost_bound
#print axioms release

end CVPRelease.FlagMul

