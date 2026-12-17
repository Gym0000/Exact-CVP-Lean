import ExactCVP.ReleaseAuxEntryWeights

/-! # The physical unsheared chart, including empty child tables

The rational pairs and the tape stride depend only on the represented
problem. The copied integer lines and target products refer to the real
cache with its actual scale. No equivalence of integer caches is required.
-/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open CVPBase (gsCoeff gsCoordinate)
open RationalChart (levelWidthSq)
open ShearRAM (cacheLines cacheTargets)
variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v : Memory}
  {s z : State} {P : Program}

namespace Job
variable (j : Job m n)

def blank := RationalReader.blanks 0 (j.cur.cols-0)
def widthSq := levelWidthSq j.basis j.blank j.level j.cut_le j.variance
def width := RationalReader.width (d:=0) (m:=j.cur.cols-0) j.basis j.cut_le j.level j.variance
def stride := ScalarBounds.tapeBound j.width (n^3)
def widthWords := (List.ofFn fun i => qw (j.widthSq i)).foldr (· ++ ·) []
def chartWords := zm (cacheLines j.current j.cut_le) ++ vw (cacheTargets j.current j.cut_le)

theorem widthWords_flat : j.widthWords = (List.ofFn fun i => qw (j.widthSq i)).flatten := by
  have eq (xs : List (List ℤ)) : xs.foldr (· ++ ·) [] = xs.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons,List.flatten_cons,ih]
  exact eq _

theorem identity : Shear.T j.blank j.level = 1 := Shear.T_aux ..

end Job

theorem plan_value (ok : Valid j) : (plan ok).Q = j.variance :=
  (SpineRise.target_spec ok.ctx.positive ok.value n j.cur.result.index).1.exactValue

theorem plan_fields (ok : Valid j) :
    ((plan ok).fields j.current).q = j.widthSq ∧
    ((plan ok).fields j.current).peak j.cur.cut = j.width := by
  rw [(plan ok).fields_eq j.current j.blank,plan_value]
  exact ⟨CacheLeaf.fields_q ok.projected.1 ok.projected.2 j.blank j.level j.cut_le j.variance,
    CacheLeaf.peak ok.projected.1 ok.projected.2 j.blank j.level j.cut_le j.variance⟩

theorem plan_stride (ok : Valid j) : (plan ok).stride j.current = j.stride := by
  change ScalarBounds.tapeBound (((plan ok).fields j.current).peak j.cur.cut) (n^3) = _
  rw [(plan_fields ok).2]
  rfl

/-- The three descriptor words and the exact arrays behind them. -/
structure Chart (ok : Valid j) (v : Memory) : Prop where
  shared : ChartPack.Shared (plan ok) j.current v
  base : v 155 = ((plan ok).F:ℤ)
  pairs : v 157 = ((plan ok).pairs:ℤ)
  stride : v 158 = (j.stride:ℤ)
  positive : 0 < j.stride
  packed : WordsAt v (v 155).toNat j.chartWords
  widths : WordsAt v (v 157).toNat j.widthWords
  next : v 113 = ((plan ok).next:ℤ)
  clean : Guest.Clean (v 113).toNat v

theorem Execution.physical (e : Execution ok P s z k) : Chart ok z.mem := by
  have out := e.chart
  have pairs : ChartPack.pairWords (plan ok) j.current = j.widthWords := by
    change (List.ofFn fun i => qw (((plan ok).fields j.current).q i)).flatten = _
    rw [(plan_fields ok).1,j.widthWords_flat]
  refine ⟨out.shared,out.base,out.ptr,out.stride.trans (congrArg Nat.cast (plan_stride ok)),
    out.bounds.2.2.1.trans_eq (plan_stride ok),?_,?_,out.next,?_⟩
  · rw [out.base,Int.toNat_natCast]
    exact out.unsheared
  · rw [out.ptr,Int.toNat_natCast,← pairs]
    exact out.pairs
  · rw [out.next,Int.toNat_natCast]
    exact e.keep.clean

theorem Chart.layout (h : Chart ok v) :
    (v 157).toNat = (v 155).toNat + j.cur.cut*j.cur.cols + 2*j.cur.cut ∧
    (v 113).toNat = (v 157).toNat + 2*j.cur.cut ∧
    (v 113).toNat = (v 155).toNat + j.cur.cut*j.cur.cols + 4*j.cur.cut := by
  simp only [h.base,h.pairs,h.next,Int.toNat_natCast]
  have add : (plan ok).pairs = (plan ok).F + j.cur.cut*j.cur.cols + 2*j.cur.cut := by
    change (plan ok).F + j.cur.cut*j.rank + j.cur.cut + j.cur.cut = _
    rw [← j.rank_eq, two_mul, ← Nat.add_assoc]
    rfl
  have finish : (plan ok).next = (plan ok).pairs + 2*j.cur.cut := rfl
  exact ⟨add,finish,by rw [finish,add]; omega⟩

theorem Chart.width (h : Chart ok v) (i : Fin j.cur.cut) :
    WordsAt v ((v 157).toNat+2*i.val) (qw (j.widthSq i)) := by
  have arr := h.widths
  rw [j.widthWords_flat,ShearRAM.words_rows _ (stride:=2) (fun _ => rfl)] at arr
  rw [Nat.mul_comm 2]
  exact arr i

/-- Read a line by the physical stride. Its diagonal is strictly positive,
and division yields both the rational target coordinate and every Gram
coefficient, including columns beyond the cut. -/
theorem Chart.line (h : Chart ok v) (i : Fin j.cur.cut) :
    let r := i.castLE j.cut_le
    let base := (v 155).toNat
    let row := fun t : Fin j.rank => v (base+i.val*j.rank+t.val)
    let rhs := v (base+j.cur.cut*j.rank+i.val)
    row = j.current.entries r ∧ rhs = j.current.target r ∧ 0 < row r ∧
    (rhs:ℚ) / row r = gsCoordinate j.basis r j.point ∧
    ∀ t, (row t:ℚ) / row r = gsCoeff j.basis r t := by
  intro r base row rhs
  have lines : Edge.TableAt v base (cacheLines j.current j.cut_le) := by
    unfold base
    rw [h.base,Int.toNat_natCast]
    exact Edge.tableAt_iff_words.mpr h.shared.lines
  have targets : Edge.RowAt v (base+j.cur.cut*j.rank) (cacheTargets j.current j.cut_le) := by
    unfold base
    rw [h.base,Int.toNat_natCast]
    exact Edge.rowAt_iff_words.mpr h.shared.targets
  have a : row = j.current.entries r := funext (lines i)
  have b : rhs = j.current.target r := targets i
  obtain ⟨_,_,d,_,q,c⟩ := CacheLeaf.raw ok.projected.1 ok.projected.2 r
  rw [a,b]
  exact ⟨rfl,rfl,d,q,c⟩

/-- The entire packed chart also suffices for the actual leaf's rational
reverse rows under the identity shear. -/
theorem Chart.request (h : Chart ok v) (ne : 0 < j.rows.length) :
    let q := j.request ne
    WordsAt v (v 157).toNat q.base.leaf.problem.widths ∧
    v 158 = (LeafPorts.stride q:ℤ) ∧
    ShearRAM.tableWords j.current 1 j.cut_le = q.base.leaf.problem.rows := by
  intro q
  have compat : ChartPack.Compatible (plan ok) j.den j.cols j.rhs q :=
    ⟨ok.projected.1,ok.projected.2,rfl,rfl,plan_value ok⟩
  obtain ⟨_,_,widths,_,stride,_,table⟩ := h.shared.request compat
  rw [h.pairs,Int.toNat_natCast]
  have eq : Shear.T q.M q.J = 1 := Shear.T_aux ..
  change ShearRAM.tableWords j.current (Shear.T q.M q.J) j.cut_le = q.base.leaf.problem.rows at table
  rw [eq] at table
  exact ⟨widths,stride,table⟩

#print axioms plan_fields
#print axioms plan_stride
#print axioms Execution.physical
#print axioms Chart.line
#print axioms Chart.request

end CVPRelease.AuxEntry
