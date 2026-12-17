import ExactCVP.ReleaseAuxFieldsBounds

/-!
# Identification of the live mark tape

A supported request is the top of a suffix of a supported joint history.
This lets the original certificate pay for the very mark reader selected
by the forest switch. No support premise is added for the projected basis.
-/

namespace CVPRelease.AuxFields

open LinftySVP.Algorithm (Program State)
open RootReturn (Data)
open ListSpine (variance desc Descent)
open RiseLoop (Request free base)
open SpineLaw (Table)
open AuxEntry (Job Valid)
open AuxSeal (args child)
open CVP.Parameters (Cost HasRate)
open SpineBudget (Signed residual increment markLimit)
open SpineLaw (Rows reindex)

variable {m n H g a L b i unit grow : ℕ} {D : Data m n} {P : Program} {s v u : State}
  {back : List (Spine.Frame n)} {hi : i+1 < (desc D H g a).frames.length} {xs : Table}

/-- All child coefficients, before the two rank casts, in their original
order. In particular this statement is valid for the empty table. -/
theorem signed_child (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back) :
    Signed (residual n D.d * increment n L) xs := by
  have cert := transport h original
  obtain ⟨history, hm, eq⟩ := (RisePrice.dist_support_iff hi).mp req.member
  have all := (SpineBudget.tape_bounds cert.law cert.allowed cert.fields hm).2.1
  rw [← eq]
  cases e : history.drop (i+1) with
  | nil => simp [SpineLaw.top, Signed]
  | cons z zs =>
    have mem : z ∈ history.drop (i+1) := by rw [e]; exact List.mem_cons_self
    exact all z (List.mem_of_mem_drop mem)

/-- Reinsert the counted table into the record's sampler. This controls
the numerical mark count even when the current projection is terminal. -/
theorem marks (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back) :
    (popped D H g a i hi xs u).marks.bits ≤ markLimit n L := by
  let j := popped D H g a i hi xs u
  have member : j.cur ∈ (desc D H g a).frames.reverse.reverse := by
    rw [List.reverse_reverse]
    exact List.getElem_mem hi
  have fields := (transport h original).fields j.cur member
  have child := RisePrice.supported h.original.start.variance original.allowed hi req.member
  have cost := SpineBudget.mark_bound fields child.typed.length (signed_child h req original)
  have eq : SpineLaw.erase j.xs = xs := SpineLaw.erase_read req.width
  change j.marks.bits ≤ _
  rw [AuxEntry.Job.marks, eq]
  exact cost.1

private theorem reindex_count {r k l p q J K : ℕ}
    (A : Spec.Basis m (15*0+r)) (t : Fin m → ℚ) (Q : ℚ) (n : ℕ)
    (hk : k ≤ 15*0+r) (hl : l ≤ 15*0+r) (e : k = l) (idx : p = q) (lev : J = K)
    (ys : Rows (15*0+r-l)) :
    (SeriesRows.prepare A hk t Q n p J (reindex (congrArg (15*0+r-·) e) ys)).count =
      (SeriesRows.prepare A hl t Q n q K ys).count := by
  subst k p J
  rw [SpineLaw.reindex_self]
  rfl

/-- The reader used by the nonempty branch has exactly the recorded tape
length. Both the search index and the cut are transported by `Valid.step`. -/
theorem tape_eq {j : Job m n} (ok : Valid j) (ne : 0 < (child ok).length) :
    (FreshForest.reader (args ok) j.basis j.point j.cur.variance (child ok) ne).reader.count =
      j.marks.bits := by
  obtain ⟨count, _⟩ := j.mark_reader
  have idx := ok.step.1
  have cut := ok.step.2.1
  have level : Forest.depth j.basis j.cur.variance n + 1 = j.level := by
    exact congrArg (fun i => SpineLaw.depth n i + 1) idx
  refine Eq.trans ?_ count.symm
  let z := Projector.step j.basis j.cur.variance n
  change (SeriesRows.prepare (d := 0) (m := j.cur.cols-0) j.basis
    (Nat.le_of_lt_succ z.cut.isLt) j.point j.cur.variance n z.index
    (Forest.depth j.basis j.cur.variance n + 1) (child ok)).count = j.series.count
  rw [AuxSeal.child_eq]
  exact reindex_count (r := j.cur.cols-0) j.basis j.point j.cur.variance n
    (Nat.le_of_lt_succ z.cut.isLt) j.cut_le cut idx level j.rows

theorem tape_bound (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back) :
    Tape (AuxRequest.facts h.original req high).1 (markLimit n L).size := by
  intro ne
  rw [tape_eq]
  exact Nat.size_le_size (marks h req original)

/-- Only the binary length of the derived mark limit enters the scalar width. -/
def fullWidth (n L b : ℕ) := width n L (b + (markLimit n L).size)

theorem fullWidth_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => fullWidth n L (B n L)) 0 :=
  width_rate (hb.add (LinkRate.addressBits_rate SpineBudget.markLimit_rate))

/-- Only the layer arrays remain external. The mark count comes from the
same original certificate and the request's own support proof. -/
theorem from_arrays (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (high : 265 ≤ base u.mem)
    (limit : free u.mem ≤ (desc D H g a).firstFree + n*grow)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (pc : v.pc.size ≤ b)
    (arrays : AuxScalar.ArrayBounds (popped D H g a i hi xs u) (u.pc+31) b) :
    AuxScalar.Bounds (AuxRequest.facts h.original req high).1 (u.pc+31) (fullWidth n L b) := by
  have le : b ≤ b + (markLimit n L).size := Nat.le_add_right ..
  exact bounds h req high limit original (hd.trans le) (hh.trans le) (pc.trans le)
    (widen arrays le) (fun ne => (tape_bound h req high original ne).trans (Nat.le_add_left ..))

#print axioms signed_child
#print axioms marks
#print axioms reindex_count
#print axioms tape_eq
#print axioms tape_bound
#print axioms fullWidth
#print axioms fullWidth_rate
#print axioms from_arrays

end CVPRelease.AuxFields
