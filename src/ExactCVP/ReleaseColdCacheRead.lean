import ExactCVP.ReleaseColdCacheTrials

/-!
# Exact observations from the two physical bases

The old and new arrays can coexist at different scales. The observations
here depend only on the return memory and dimensions. In particular the
denominator used to decode the rational instance is read from the new
cache itself.
-/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (Memory State Program WellFormed bits run)
open CVP.Parameters (Schedule Cost HasRate Fits hot cold)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open CanonGate (start)
open CountGate (output)
open GridSwitch (listAt upperBase next)
open RSA.RAM.Lib (WordsAt)
open Edge (TableAt RowAt)

variable {m n g f b : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {a : Bases} {s v : Memory}
  {z y : State} {P : Program}

open GramScale (columns rhs)
open CVPBase (gsLengthSq gsCoordinate gsCoeff)
variable {p q : ℕ} {B : Basis m n}

def readCache (s : Memory) (n : ℕ) : LevelReuse.Cache n :=
  let b := (s 227).toNat
  ⟨s (CacheRAM.denominator b n), Edge.rowView s (CacheRAM.predecessors b n) n,
    Edge.tableView s b n n, Edge.rowView s (CacheRAM.targets b n) n⟩

def readBasis (s : Memory) (m n : ℕ) : Basis m n :=
  fun i j => (s ((s 226).toNat + j.val*m + i.val) : ℚ) / ((readCache s n).denominator : ℚ)

def readTarget (s : Memory) (m n : ℕ) : Fin m → ℚ :=
  fun i => (s ((s 226).toNat + n*m + i.val) : ℚ) / ((readCache s n).denominator : ℚ)

theorem observed_cache {C : LevelReuse.Cache n}
    (h : CacheRAM.Materialized (s 227).toNat C s) : readCache s n = C := by
  have e : Edge.tableView s (s 227).toNat n n = C.entries :=
    funext fun i => funext (h.entries i)
  have p : Edge.rowView s (CacheRAM.predecessors (s 227).toNat n) n = C.before := funext h.prev
  have y : Edge.rowView s (CacheRAM.targets (s 227).toNat n) n = C.target := funext h.target
  simp only [readCache, h.den, e, p, y]

theorem observed (data : GramRAM.Packed s (s 226).toNat (columns B t) (rhs B t))
    (cache : CacheRAM.Materialized (s 227).toNat (LevelReuse.prepare B t) s) :
    readCache s n = LevelReuse.prepare B t ∧ readBasis s m n = B ∧ readTarget s m n = t := by
  have den : (readCache s n).denominator = (Twice.inputDen B t : ℤ) := cache.den
  have rep := GramRebase.original B t
  have pos : ((Twice.inputDen B t : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr rep.pos.ne'
  refine ⟨observed_cache cache, ?_, ?_⟩
  · ext i j
    rw [readBasis, den, data.col j i, rep.entry, mul_comm, mul_div_cancel_right₀ _ pos]
  · funext i
    have val := congrFun rep.vector i
    simp only [GramCore.cast_eq, Pi.smul_apply, smul_eq_mul] at val
    rw [readTarget, den, data.target i, val, mul_comm, mul_div_cancel_right₀ _ pos]

theorem Output.observed (h : Output p q f B t s v) :
    readCache v n = LevelReuse.prepare B t ∧ readBasis v m n = B ∧ readTarget v m n = t :=
  ColdCache.observed h.read.1 h.read.2.1

theorem Ready.observed (h : Ready c A t x us y) :
    readCache y.mem n = LevelReuse.prepare (replay A x n).basis t ∧
    readBasis y.mem m n = (replay A x n).basis ∧ readTarget y.mem m n = t :=
  ColdCache.observed h.packed h.cache

/-- The cold call with data decoded from RAM agrees at every requested
width. This is equality of the actual call for any bit supply. -/
theorem Ready.direct {M : Type → Type} [Monad M] (h : Ready c A t x us y)
    (supply : RecPlan.SupplyBits M) (u : ℚ) :
    GridArgs.directCall (readBasis y.mem m n) (readTarget y.mem m n) supply y.mem u =
      GridSolve.direct (replay A x n).basis t supply c us u := by
  rw [h.observed.2.1, h.observed.2.2]
  exact h.samples.1.direct_eq t supply h.samples.2 u

theorem Transition.observed_law (h : Transition P c A t x us z y) (Z : Program) (T : ℕ → ℕ) :
    Positions.walk (readBasis y.mem m n) (readTarget y.mem m n) y.mem c Z T =
      Positions.walk (replay A x n).basis t z.mem c Z T := by
  rw [h.post.observed.2.1, h.post.observed.2.2]
  exact h.law Z T

theorem Output.rational (h : Output p q f B t s v) (full : LinearIndependent ℚ B.col)
    (i : Fin n) :
    let a := (v 227).toNat
    let d := v (CacheRAM.predecessors a n+i.val)
    let e := v (CacheRAM.diagonals a n+i.val)
    let D := v 220
    0 < D ∧ 0 < d ∧ 0 < e ∧ (e : ℚ) / (d * (D : ℚ)^2) = gsLengthSq B i ∧
      (v (CacheRAM.targets a n+i.val) : ℚ) / e = gsCoordinate B i t ∧
      ∀ j : Fin n, (v (a+i.val*n+j.val) : ℚ) / e = gsCoeff B i j := by
  have row := CacheRAM.rational_readout h.read.2.1 full i
  rw [h.read.2.2.2.1] at row
  exact row

/-- Incompatibility can already be detected from the last cache word.
It persists after the cold rebuild because that entire interval is framed. -/
theorem Origin.incompatible (h : Origin c A t x us a g s)
    (ne : Twice.inputDen A t ≠ Twice.inputDen (replay A x n).basis t) :
    ¬ CacheRAM.Materialized (RawCache.base g m n) (LevelReuse.prepare (replay A x n).basis t) s := by
  intro other
  have eq : (Twice.inputDen A t : ℤ) = (Twice.inputDen (replay A x n).basis t : ℤ) :=
    h.raw.den.symm.trans other.den
  exact ne (Int.natCast_inj.mp eq)

#print axioms observed
#print axioms Output.rational
#print axioms Ready.direct
#print axioms Transition.observed_law
#print axioms Origin.incompatible
end CVPRelease.ColdCache
