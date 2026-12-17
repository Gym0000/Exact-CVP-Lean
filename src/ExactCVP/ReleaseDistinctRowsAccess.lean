import ExactCVP.ReleaseDistinctRowsPlaced

/-! # Every indirect instruction of the physical gather -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp
open Split (IntTable)

open Edge (Log Observed loopLog loopLog_length)
open Chunks (blockLog indirect)
open PackRows (forward)

variable {W : Window} {m : Mem} {src ids dst n p : ℕ}
variable {Y : IntTable n p} {ys : List (Fin n)} {x : Fin p → ℤ}

/-- The first two instructions in each iteration are a matching
load and store of one signed coordinate. -/
def moveLog (a b : ℕ) (x : Fin p → ℤ) (t : Fin p) : Log :=
  [some (.read (a+(forward t).val) (x (forward t))),
   some (.write (b+(forward t).val) (x (forward t))), none, none, none]

def rowLog (a b : ℕ) (x : Fin p → ℤ) : Log := loopLog (moveLog a b x) p le_rfl

def pickLog (ids : ℕ) (ys : List (Fin n)) (j : Fin ys.length) : Log :=
  [none, none, some (.read (ids+j.val) ((ys.get j).val : ℤ)), none]

def visitLog (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n)) (t : Fin ys.length) : Log :=
  let j := forward t
  let i := ys.get j
  pickLog ids ys j ++ (List.replicate 5 none ++ rowLog (src+i.val*p) (dst+j.val*p) (Y i))

def gatherLog (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n)) : Log :=
  [none, none] ++ loopLog (visitLog src ids dst Y ys) ys.length le_rfl

theorem rowLog_length (a b : ℕ) (x : Fin p → ℤ) : (rowLog a b x).length = rowTicks p :=
  loopLog_length (ticks := 5) (fun _ => rfl) p le_rfl

theorem visitLog_length (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n))
    (t : Fin ys.length) : (visitLog src ids dst Y ys t).length = visitTicks p := by
  simp only [visitLog, List.length_append, rowLog_length]
  rfl

theorem gatherLog_length (src ids dst : ℕ) (Y : IntTable n p) (ys : List (Fin n)) :
    (gatherLog src ids dst Y ys).length = gatherTicks ys.length p := by
  rw [gatherLog, List.length_append, loopLog_length (visitLog_length src ids dst Y ys)]
  rfl

theorem row_accesses {a b : ℕ} (lay : Edge.RowLayout W a b p)
    (free : Disjoint (rg a p) (rg b p)) (fit : Edge.Fits (W.env 0).width x)
    (cur : Cursor m a b p) (data : Edge.RowAt m a x) :
    Observed copyRow m (rowLog a b x) := by
  have start : Copying a b x p m := ⟨by simpa using cur, data, fun _ hj => by omega⟩
  refine Observed.countdown (reg := 26) (I := Copying a b x) (ticks := 5)
    (f := moveLog a b x) (fun _ => rfl) (fun _ _ h => h.cur.rem) (fun _ _ h => h.control lay)
    (fun _ _ ht h => h.step lay free fit ht) ?_ start
  intro t s h
  have source : (s 24).toNat = a+(forward t).val := by rw [h.cur.fromPtr, Int.toNat_natCast]; rfl
  have dest : (s 25).toNat = b+(forward t).val := by rw [h.cur.toPtr, Int.toNat_natCast]; rfl
  apply Observed.ops _ (by simp [moveOps, Named.Op.lower])
  simp [moveOps, blockLog, Named.Op.lower, opInstruction, evalOp, indirect, Finsupp.update_apply,
    source, dest, h.source (forward t), moveLog]

theorem visit_accesses (lay : GatherLayout W src ids dst n ys.length p)
    (hn : n ≤ W.hi) (fit : Edge.FitsTable (W.env 0).width Y)
    (t : Fin ys.length) (h : Gathering src ids dst Y ys (t.val+1) m) :
    Observed visit m (visitLog src ids dst Y ys t) := by
  let j := forward t
  let i := ys.get j
  have rank : j.val + (t.val+1) = ys.length := by dsimp [j, forward]; omega
  have lookup : Observed (block pickOps) m (pickLog ids ys j) := by
    apply Observed.ops _ (by simp [pickOps, Named.Op.lower])
    have sub : (ys.length : ℤ) - ((t.val : ℤ)+1) = j.val := by omega
    have eff : ((ids : ℤ)+j.val).toNat = ids+j.val := by omega
    have high := lay.stream.high
    have ne (r : ℕ) (hr : r ≤ 256) : ids+j.val ≠ r := by omega
    simp [pickOps, blockLog, Named.Op.lower, opInstruction, evalOp, indirect, Finsupp.update_apply,
      h.rem, h.input.args.stream, h.input.args.count, sub, eff, ne, h.input.read j, pickLog]
  obtain ⟨s, first, _, idx, val⟩ := pick_exact lay.stream h.input.args j i hn rank
    h.rem h.one (h.input.read j)
  have small : ({20, 21, 24} : Finset ℕ) ⊆ gatherRegs := by decide
  have data := h.input.keep lay (first.frame.mono (small.trans Finset.subset_union_left))
  obtain ⟨u, next, cur⟩ := point_exact lay data.args i j hn
    ((first.frame _ (by decide)).trans h.one) val idx
  have sub : rowRegs ⊆ gatherRegs := Finset.subset_union_right
  have rows := data.keep lay (next.frame.mono (sub.trans Finset.subset_union_left))
  have free := Disjoint.mono (row_sub src p i) (row_sub dst p j) lay.sourceFree
  have point : Observed (block pointOps) s (List.replicate 5 none) :=
    Observed.ops _ (by simp [pointOps, Named.Op.lower]) rfl
  exact lookup.seq first rfl (point.seq next rfl
    (row_accesses (lay.rows i j) free (fit i) cur (rows.table i)))

/-- A tick-indexed observation of the caller's actual opcodes and effective
addresses, including the case of one ID load and zero payload accesses
per selected row when p = 0. -/
theorem gather_accesses (lay : GatherLayout W src ids dst n ys.length p)
    (input : GatherInput src ids dst Y ys m) (hn : n ≤ W.hi)
    (fit : Edge.FitsTable (W.env 0).width Y) :
    Observed gather m (gatherLog src ids dst Y ys) := by
  obtain ⟨s, first, one, rem⟩ := init_exact lay.stream input.args.count
  have init := first.enlarge (show gatherRegs ⊆ gatherWrites dst ys.length p from
    Finset.subset_union_left)
  have start : Gathering src ids dst Y ys ys.length s :=
    ⟨input.keep lay init.frame, rem, one, fun _ hj => by omega⟩
  have beginLog : Observed (block initOps) m [none,none] :=
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl
  apply beginLog.seq first rfl
  exact Observed.countdown (reg := 20) (I := Gathering src ids dst Y ys)
    (visitLog_length src ids dst Y ys) (fun _ _ h => h.rem)
    (fun _ _ h => h.control lay) (fun _ _ ht h => h.step lay hn fit ht)
    (fun t _ h => visit_accesses lay hn fit t h) start

#print axioms gatherLog
#print axioms gather_accesses

end CVPRelease.DistinctRows
