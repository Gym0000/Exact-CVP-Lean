import ExactCVP.ReleaseListHeadersPlaced

/-!
# Reading the list input back through the published addresses

The wire target t₀ and the scored query t are distinct parameters.
The basis prefix for correction fuel is always taken from the former.
-/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open Spec (Basis Coeff)
open CVPBase.Distance (denominator denominator_pos)
open Edge (TableAt RowAt tableView rowView)
open ScoreRAM (clearedX clearedV)
open GramScale (columns rhs)
open GridArgs (ratioAt ratioAt_eq)

variable {m n p : ℕ} {B : Basis m n} {t₀ t : Fin m → ℚ} {a : Args} {d : View}
  {s u : Memory} {v : Variant} {P : Program} {x y : State}

structure Resident (a : Args) (d : View) (B : Basis m n) (t₀ t : Fin m → ℚ) (s : Memory) : Prop where
  wireHigh : 257 ≤ a.p
  matrixHigh : 257 ≤ d.matrix
  targetHigh : 257 ≤ d.target
  columnsHigh : 257 ≤ d.columns
  cacheHigh : 257 ≤ a.cache
  wire : WordsAt s a.p (CVPRelease.Input.fields B t₀)
  scale : d.D = denominator B t
  matrix : TableAt s d.matrix (clearedX B t)
  target : RowAt s d.target (clearedV B t)
  packed : GramRAM.Packed s d.columns (columns B t) (rhs B t)
  cache : CacheRAM.Materialized a.cache (LevelReuse.prepare B t) s

theorem Resident.keep (r : Resident a d B t₀ t s) (fr : GridArgs.High s u) :
    Resident a d B t₀ t u := by
  have lm := r.matrixHigh
  have lt := r.targetHigh
  have lc := r.columnsHigh
  have lk := r.cacheHigh
  exact ⟨r.wireHigh, lm, lt, lc, lk, fr.words r.wireHigh r.wire, r.scale,
    fun i j => (fr _ (by omega)).trans (r.matrix i j),
    fun i => (fr _ (by omega)).trans (r.target i),
    fun j hj i => (fr _ (by omega)).trans (r.packed j hj i),
    WarmClear.Caches.keep_cache r.cache (fun i lo _ => fr i (by omega))⟩

/-- All observers below take their addresses from the returned memory. -/
structure Readback (B : Basis m n) (t₀ t : Fin m → ℚ) (s : Memory) : Prop where
  original : WordsAt s (s 180).toNat (CVPRelease.Input.fields B t₀)
  fields : WordsAt s (s 180).toNat (Spec.basisFields B)
  scale : s 163 = (denominator B t : ℤ)
  positive : 0 < s 163
  multiplier : s 185 = (denominator B t : ℤ)
  matrix : TableAt s (s 181).toNat (clearedX B t)
  target : RowAt s (s 182).toNat (clearedV B t)
  packed : GramRAM.Packed s (s 162).toNat (columns B t) (rhs B t)
  cache : CacheRAM.Materialized (s 188).toNat (LevelReuse.prepare B t) s

theorem readback (h : Header m n a d s) (r : Resident a d B t₀ t s) : Readback B t₀ t s := by
  have fields : WordsAt s a.p (Spec.basisFields B) :=
    (WarmTargets.words_split.mp r.wire).1
  constructor <;> simp only [h.wire, h.gramScale, h.scoreScale, h.matrix, h.target, h.columns,
    h.cache, Int.toNat_natCast, r.scale]
  · exact r.wire
  · exact fields
  · exact Int.natCast_pos.mpr (denominator_pos ..)
  · exact r.matrix
  · exact r.target
  · exact r.packed
  · exact r.cache

theorem Placed.readback (r : Placed v m n a d P x y) (src : Resident a d B t₀ t x.mem) :
    Readback B t₀ t y.mem := ListHeaders.readback r.header (src.keep r.kept.high)

namespace Readback
variable (h : Readback B t₀ t s)
include h

theorem scoring :
    tableView s (s 181).toNat m n = clearedX B t ∧ rowView s (s 182).toNat m = clearedV B t :=
  ⟨funext fun i => funext (h.matrix i), funext h.target⟩

theorem score (z : Coeff n) :
    (ScoreRAM.score (tableView s (s 181).toNat m n) (rowView s (s 182).toNat m) z : ℚ) =
      (s 185 : ℚ)^2 * Tiny.score B t z := by
  rw [h.scoring.1, h.scoring.2, h.multiplier, Int.cast_natCast]
  exact ScoreRAM.score_scaled ..

theorem gram :
    tableView s (s 162).toNat n m = columns B t ∧
    rowView s ((s 162).toNat + n*m) m = rhs B t ∧
    GramRebase.Represents (tableView s (s 162).toNat n m)
      (rowView s ((s 162).toNat + n*m) m) (s 163) B t := by
  have hx : tableView s (s 162).toNat n m = columns B t :=
    funext fun j => funext (h.packed.col j)
  have hy : rowView s ((s 162).toNat + n*m) m = rhs B t := funext h.packed.target
  refine ⟨hx, hy, ?_⟩
  rw [hx, hy, h.scale, ← Twice.inputDen_eq]
  exact GramRebase.original ..

theorem cached :
    HotSetup.cacheView s (s 188).toNat n = LevelReuse.prepare B t ∧
    WordsAt s (s 188).toNat (CacheRAM.words (LevelReuse.prepare B t)) ∧
    s (CacheRAM.denominator (s 188).toNat n) = s 163 ∧ s 163 = s 185 := by
  refine ⟨HotSetup.read_cache h.cache, h.cache.flat, ?_, h.scale.trans h.multiplier.symm⟩
  rw [h.cache.den, h.scale, ← Twice.inputDen_eq]
  rfl

theorem rational (full : LinearIndependent ℚ B.col) (i : Fin n) :
    let r := (s 188).toNat
    let e := s (CacheRAM.diagonals r n+i.val)
    let b := s (CacheRAM.predecessors r n+i.val)
    0 < b ∧ 0 < e ∧ (e : ℚ) / (b * (s 163 : ℚ)^2) = CVPBase.gsLengthSq B i ∧
      (s (CacheRAM.targets r n+i.val) : ℚ) / e = CVPBase.gsCoordinate B i t ∧
      ∀ j : Fin n, (s (r+i.val*n+j.val) : ℚ) / e = CVPBase.gsCoeff B i j := by
  have q := (CacheRAM.rational_readout h.cache full i).2
  rw [h.cached.2.2.1] at q
  exact q

end Readback

/-- Raw grid scale and raw margin are copied independently. -/
theorem Header.ratios (h : Header m n a d s) :
    ratioAt s 171 = (a.x : ℚ) / a.y ∧ ratioAt s 186 = (a.b : ℚ) / a.q := by
  simp only [ratioAt_eq, show 171+1 = 172 from rfl, show 186+1 = 187 from rfl,
    h.x, h.y, h.b, h.q, Int.cast_natCast, and_self]

def prefixRows (s : Memory) (n : ℕ) := MoveStream.read s n (s 183).toNat (s 184).toNat

theorem Header.move_length (h : Header m n a d s) : (prefixRows s n).length = a.K := by
  rw [prefixRows, MoveStream.read_length, h.count, Int.toNat_natCast]

theorem Header.rowsAt (h : Header m n a d s) :
    CorrBatch.Rows s a.moves (prefixRows s n) := by
  intro i z hz
  have hi := (List.getElem?_eq_some_iff.mp hz).choose
  rw [h.move_length] at hi
  rw [prefixRows, h.moves, h.count, Int.toNat_natCast, Int.toNat_natCast,
    List.getElem?_eq_getElem (by rw [MoveStream.read_length]; exact hi), MoveStream.read_get _ _ _ _ _ hi] at hz
  obtain rfl := Option.some.inj hz
  exact fun _ => rfl

/-- An arbitrary later allocation preserving the move table needs no
entry condition on the old list output, including when n or K is zero. -/
theorem Placed.moves (r : Placed v m n a d P x y) (high : 257 ≤ a.moves) :
    prefixRows y.mem n = MoveStream.read x.mem n a.moves a.K := by
  rw [prefixRows, r.header.moves, r.header.count, Int.toNat_natCast, Int.toNat_natCast]
  exact r.kept.high.read high n a.K

theorem Placed.take (r : Placed v m n a d P x y) (high : 257 ≤ a.moves)
    {us : List (Coeff n)} (rows : TableAt x.mem a.moves us.get) (count : a.K ≤ us.length) :
    prefixRows y.mem n = us.take a.K ∧ (us.take a.K).length = a.K ∧
    CorrBatch.Rows y.mem (y.mem 183).toNat (us.take a.K) := by
  have eq : prefixRows y.mem n = us.take a.K := by
    rw [r.moves high, ← GridArgs.read_take x.mem n a.moves count, RunArgs.read_eq rfl rows]
  rw [← eq, r.header.moves, Int.toNat_natCast]
  exact ⟨rfl, r.header.move_length, r.header.rowsAt⟩

#print axioms Resident.keep
#print axioms readback
#print axioms Readback.score
#print axioms Readback.gram
#print axioms Readback.cached
#print axioms Readback.rational
#print axioms Header.ratios
#print axioms Placed.take
end CVPRelease.ListHeaders
