import ExactCVP.ReleaseHotSetupStage

/-! # Reading the two list inputs without a logical tape or a supplied basis -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open WarmClear (leftBase rightBase readBasis readTarget readTag readX readV scaleAt ForList)
open WarmClear.Caches (leftCache rightCache)
open GridArgs (ratioAt)
open CacheRAM (Materialized targets diagonals predecessors denominator)
open CVPBase (gsLengthSq gsCoordinate gsCoeff)

variable {p F m n b q r : ℕ} {s : Memory} {B : Basis m n} {t : Fin m → ℚ}
  {w : Tape n} {c : Bool} {P : Program} {x : State} {μ : PMF (Flow.Exit (Tape n))}

def rawMatrix (s : Memory) (p m n : ℕ) : Basis m n :=
  fun i j => ratioAt s (p+2*n*i.val+2*j.val)

def rawVector (s : Memory) (p m : ℕ) : Fin m → ℚ := fun i => ratioAt s (p+2*i.val)

theorem pair {z : ℚ} (h : WarmTargets.PairAt s p z) : ratioAt s p = z := by
  rw [GridArgs.ratioAt_eq, h.num, h.den, Int.cast_natCast, Rat.num_div_den]

theorem raw_matrix (h : WarmTargets.MatrixAt s p B) : rawMatrix s p m n = B :=
  funext fun i => funext fun j => pair (h i j)

theorem raw_vector (h : WarmTargets.ArrayAt s p t) : rawVector s p m = t :=
  funext fun i => pair (h i)

def tapeView (s : Memory) (n : ℕ) : Tape n :=
  fun i => decide (s ((s 200).toNat+i.val) = 2)

def cacheView (s : Memory) (a n : ℕ) : LevelReuse.Cache n :=
  ⟨s (denominator a n), Edge.rowView s (predecessors a n) n,
    Edge.tableView s a n n, Edge.rowView s (targets a n) n⟩

theorem read_cache {C : LevelReuse.Cache n} (h : Materialized q C s) :
    cacheView s q n = C := by
  have prev : Edge.rowView s (predecessors q n) n = C.before := funext h.prev
  have mat : Edge.tableView s q n n = C.entries := funext fun i => funext (h.entries i)
  have tgt : Edge.rowView s (targets q n) n = C.target := funext h.target
  rw [cacheView, h.den, prev, mat, tgt]

/-- The rational and integer representations at one of the two returned pointers. -/
structure Side (q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  list : ForList q B t s
  matrix : rawMatrix s q m n = B
  target : rawVector s (q+2*(m*n)) m = t
  basis : readBasis s q m n = B
  query : readTarget s q m n = t
  columns : readX s q m n = GramScale.columns B t
  rhs : readV s q m n = GramScale.rhs B t

theorem side (h : WarmClear.Cleared q B t s) : Side q B t s :=
  ⟨h.forList, raw_matrix h.originals.1, raw_vector h.originals.2,
    h.basis, h.target, h.gram.1, h.gram.2.1⟩

/-- A complete cache, including the rational meaning of every physical pivot,
right hand side and coefficient. The denominator is the side's own scale. -/
structure Gram (q r : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  materialized : Materialized r (LevelReuse.prepare B t) s
  flat : WordsAt s r (CacheRAM.words (LevelReuse.prepare B t))
  read : cacheView s r n = LevelReuse.prepare B t
  common : s (denominator r n) = s (scaleAt q m n)
  rational : ∀ i : Fin n,
    let d := s (predecessors r n+i.val)
    let e := s (diagonals r n+i.val)
    let D := s (denominator r n)
    0 < D ∧ 0 < d ∧ 0 < e ∧
    (e : ℚ) / (d * (D : ℚ)^2) = gsLengthSq B i ∧
    (s (targets r n+i.val) : ℚ) / e = gsCoordinate B i t ∧
    ∀ j : Fin n, (s (r+i.val*n+j.val) : ℚ) / e = gsCoeff B i j

theorem gram (h : WarmClear.Cleared q B t s) (a : Materialized r (LevelReuse.prepare B t) s)
    (rank : LinearIndependent ℚ B.col) : Gram q r B t s :=
  ⟨a, a.flat, read_cache a, a.den.trans h.scale.symm, CacheRAM.rational_readout a rank⟩

namespace Output
variable (o : Output c p F b B t w s)
include o

theorem tag : readTag s (s 218).toNat n = w := by
  rw [o.ptr.lift, Int.toNat_natCast]
  funext i
  rw [readTag, o.lift i, bitLift]
  cases w i <;> decide

theorem tape : tapeView s n = w := by
  funext i
  rw [tapeView, o.warm.regs.base, Int.toNat_natCast]
  change decide (s ((bases p F m n).tape+i.val) = 2) = w i
  rw [o.warm.input.tape i]
  cases w i <;> decide

theorem shift_words : WordsAt s (s 218).toNat (List.ofFn (bitLift w)) := by
  rw [o.ptr.lift, Int.toNat_natCast]
  exact Edge.rowAt_iff_words.mp o.lift

theorem original :
    rawMatrix s ((s 239).toNat+2) m n = B ∧
    rawVector s ((s 239).toNat+2+2*(m*n)) m = t := by
  rw [o.ports.base, Int.toNat_natCast]
  exact ⟨raw_matrix o.warm.input.matrix, raw_vector o.warm.input.target⟩

theorem sides : Side (s 219).toNat B (queries B t w).1 s ∧
    Side (s 232).toNat B (queries B t w).2 s := by
  rw [o.ptr.left, o.ptr.right, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨side o.left, side o.right⟩

theorem caches (hc : c = true) (rank : LinearIndependent ℚ B.col) :
    Gram (s 219).toNat (s 233).toNat B (queries B t w).1 s ∧
    Gram (s 232).toNat (s 234).toNat B (queries B t w).2 s := by
  simp only [o.ptr.left, o.ptr.right, o.ptr.first, o.ptr.second, Int.toNat_natCast]
  exact ⟨gram o.left (o.cached hc).first rank, gram o.right (o.cached hc).second rank⟩

theorem joint : WarmClear.observe s (s 218).toNat m n = (queries B t w, bitLift w) := by
  rw [o.ptr.lift, Int.toNat_natCast]
  exact Prod.ext (Prod.ext o.left.target o.right.target) (funext o.lift)

/-- The two integer Grams may use different scales. Their cross products
agree entry by entry, even before rational decoding. -/
theorem common (i : Fin m) (j : Fin n) :
    let l := (s 219).toNat
    let r := (s 232).toNat
    readX s l m n j i * s (scaleAt r m n) = readX s r m n j i * s (scaleAt l m n) := by
  intro l r
  have left := o.sides.1.list.represents.entry i j
  have right := o.sides.2.list.represents.entry i j
  apply Int.cast_injective (α := ℚ)
  dsimp [l, r]
  rw [Int.cast_mul, Int.cast_mul, left, right]
  ring

theorem recover :
    readTarget s (s 219).toNat m n - readTarget s (s 232).toNat m n = t := by
  rw [o.sides.1.query, o.sides.2.query, ActualTags.queries_eq]
  funext i
  simp [Twice.shifted]

theorem warm_clear (hc : c = false) :
    WarmClear.Result (bases p F m n) (shift F m n) b B t w s := by
  subst c
  exact ⟨o.warm, o.height, o.next, o.lift, o.left, o.right⟩

theorem complete (hc : c = true) :
    WarmClear.Caches.Complete (bases p F m n) (shift F m n) B t w s := by
  have pair := o.cached hc
  have obs := o.joint
  rw [o.ptr.lift, Int.toNat_natCast] at obs
  subst c
  exact ⟨o.left, o.right, pair.first, pair.second, o.next, o.lift, obs,
    o.warm.input, o.warm.left, o.warm.right⟩

end Output

/-- A joint observation using direct registers and returned memory only. -/
def inspect (s : Memory) (m n : ℕ) :=
  (tapeView s n, readTag s (s 218).toNat n, Edge.rowView s (s 218).toNat n,
    rawMatrix s ((s 239).toNat+2) m n, rawVector s ((s 239).toNat+2+2*(m*n)) m,
    readBasis s (s 219).toNat m n, readTarget s (s 219).toNat m n,
    readBasis s (s 232).toNat m n, readTarget s (s 232).toNat m n)

def expected (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) :=
  (w, w, bitLift w, B, t, B, (queries B t w).1, B, (queries B t w).2)

theorem Output.inspect_eq (o : Output c p F b B t w s) : inspect s m n = expected B t w := by
  have row : Edge.rowView s (s 218).toNat n = bitLift w := congrArg Prod.snd o.joint
  rw [inspect, o.tape, o.tag, row, o.original.1, o.original.2, o.sides.1.basis,
    o.sides.1.query, o.sides.2.basis, o.sides.2.query]
  rfl

theorem Execution.joint (h : Execution c P x p F b B t μ) :
    μ.map (fun e => inspect e.state.mem m n) = (Draw.fairBits n).map (expected B t) :=
  h.observe (fun v => inspect v m n) (expected B t) fun _ _ out => out.result.inspect_eq

theorem Execution.joint_caches (h : Execution true P x p F b B t μ) :
    μ.map (fun e => (inspect e.state.mem m n, cacheView e.state.mem (e.state.mem 233).toNat n,
      cacheView e.state.mem (e.state.mem 234).toNat n)) =
    (Draw.fairBits n).map (fun w => (expected B t w, LevelReuse.prepare B (queries B t w).1,
      LevelReuse.prepare B (queries B t w).2)) := by
  refine h.observe (fun v => (inspect v m n, cacheView v (v 233).toNat n,
    cacheView v (v 234).toNat n)) (fun w => (expected B t w,
    LevelReuse.prepare B (queries B t w).1, LevelReuse.prepare B (queries B t w).2)) ?_
  intro w z out
  have a := out.result
  simp only [a.inspect_eq, a.ptr.first, a.ptr.second, Int.toNat_natCast,
    read_cache (a.cached rfl).first, read_cache (a.cached rfl).second]

#print axioms Output.sides
#print axioms Output.caches
#print axioms Output.common
#print axioms Output.complete
#print axioms Execution.joint
#print axioms Execution.joint_caches
end CVPRelease.HotSetup
