import ExactCVP.ReleaseAuxEntrySpine

/-! # Reading the original suffix indices and changing the common scale -/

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

open ShearRAM (cacheLines cacheTargets)
variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v : Memory}
  {s z : State} {P : Program}

/-- Forget only the proof of the new column count. Each integer, including
the diagonal used to decode its own row, remains exactly the one stored. -/
theorem suffix_words {l c : ℕ} (X : Data m n) (y : Column m) (D : ℤ)
    (eq : n-k = l) (hk : c ≤ n-k) (hc : c ≤ l) :
    let C := CacheLeaf.suffixCache X y D eq
    let B := LayerCache.current X y D k
    zm (cacheLines C hc) ++ vw (cacheTargets C hc) =
      zm (cacheLines B hk) ++ vw (cacheTargets B hk) := by
  subst l
  rfl

theorem Handoff.unsheared (h : Handoff ok v) :
    let C := LayerCache.current j.X j.y j.D j.cur.start
    let p := (v 155).toNat
    WordsAt v p (zm (cacheLines C j.cur.cut_le) ++ vw (cacheTargets C j.cur.cut_le)) ∧
    Edge.TableAt v p (cacheLines C j.cur.cut_le) ∧
    Edge.RowAt v (p+j.cur.cut*j.cur.cols) (cacheTargets C j.cur.cut_le) := by
  intro C p
  have eq : j.chartWords =
      zm (cacheLines C j.cur.cut_le) ++ vw (cacheTargets C j.cur.cut_le) :=
    suffix_words j.X j.y j.D j.rank_eq j.cur.cut_le j.cut_le
  have data := h.chart.packed
  rw [eq] at data
  refine ⟨data,?_⟩
  rw [ShearRAM.words_append,ShearRAM.matrix_length] at data
  exact ⟨Edge.tableAt_iff_words.mpr data.1,Edge.rowAt_iff_words.mpr data.2⟩

/-- Changing the integer presentation leaves the rational job fixed.
The two physical cache and chart word lists need not be equal. -/
def Job.withSource (j : Job m n) (U : Data m n) (w : Column m) (d : ℤ) : Job m n :=
  {j with X := U, y := w, D := d}

theorem Valid.withSource (ok : Valid j) {U : Data m n} {w : Column m} {d : ℤ}
    (rep : Represents U w d j.A j.t) : Valid (j.withSource U w d) :=
  ⟨ok.layout,ok.childHigh,ok.childEnd,rep,ok.full,ok.prev,ok.ctx,ok.edge,ok.previous,ok.value⟩

theorem Valid.rescale (ok : Valid j) {f : ℤ} (hf : 0 < f) :
    Valid (j.withSource (fun a i => f*j.X a i) (fun i => f*j.y i) (f*j.D)) :=
  ok.withSource (CacheLeaf.rescale ok.rep hf)

/-- For any second representation the same code serves the same reader.
Only the packed lines and their integer interpretation use the new input.
This theorem permits a new live state and an unrelated surrounding program. -/
theorem change_scale (ok : Valid j) {U : Data m n} {w : Column m} {d : ℤ}
    (rep : Represents U w d j.A j.t)
    (input : Input (j.withSource U w d) s) (site : At P s.pc (program s.pc)) :
    let q := j.withSource U w d
    let valid := ok.withSource rep
    ∃ z k, Execution valid P s z k ∧
      WordsAt z.mem (z.mem 155).toNat q.chartWords ∧
      WordsAt z.mem (z.mem 157).toNat j.widthWords ∧ z.mem 158 = (j.stride:ℤ) ∧
      WordsAt z.mem ((z.mem 151).toNat-(z.mem 150).toNat) j.weightWords ∧
      WordsAt z.mem (z.mem 151).toNat j.sums ∧ markBits z.mem = j.marks.bits ∧
      z.mem 181 = (GramCore.run U w j.cur.start).denom * d ∧
      Represents q.cols q.rhs (z.mem 181) j.basis j.point ∧
      Backsolve.Target q.current.entries q.current.target j.basis j.point := by
  intro q valid
  obtain ⟨z,k,e⟩ := execute valid input site
  have h := e.handoff
  have scores := h.meaning.scores
  exact ⟨z,k,e,h.chart.packed,h.chart.widths,h.chart.stride,h.weights.individual,
    h.weights.cumulative,h.mark_length,scores.exactScale,scores.castRep,scores.backsolve⟩

/-- The mathematical call that will consume the prepared reader. The
margin is decoded from 177 and 178 and uses the previous winning index. -/
theorem Handoff.recorded (h : Handoff ok v) {M : Type → Type} [Monad M]
    (supply : RecPlan.SupplyBits M) :
    SpineLaw.recorded supply j.A j.t (SpineLaw.confidence n) j.parent j.cur
        (SpineLaw.erase j.xs) =
      RecPlan.emit supply (Projector.image j.A j.cur.start) j.point j.cur.variance
        (SpineRise.ratio (SpineRise.targetPair v)) n (j.args.b + j.args.ell)
        (SpineLaw.reindex (SpineLaw.child_rank ok.ctx) j.xs) := by
  rw [h.meaning.margin.2.2]
  exact SpineLaw.recorded_typed supply ok.ctx j.t _ j.parent j.xs

#print axioms suffix_words
#print axioms Handoff.unsheared
#print axioms Valid.rescale
#print axioms change_scale
#print axioms Handoff.recorded

end CVPRelease.AuxEntry
