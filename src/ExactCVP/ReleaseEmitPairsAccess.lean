import ExactCVP.ReleaseEmitPairsOrder

/-! # No speculative access to a pair, an unused word or an output operand -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m : Mem} {p : Bases} {u n h w b D : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

def Safe (W : Window) (p : Bases) (u n h w b : ℕ) (m : Mem) : Access → Prop
  | .read q z => 256 < q ∧ q < W.hi ∧ q ∈ sources p u n h ∧ q ∉ outputs p n h ∧
      m q = z ∧ LinftySVP.Algorithm.bits z ≤ max u.size (max w b)
  | .write q z => 256 < q ∧ q < W.hi ∧ q ∈ outputs p n h ∧ q ∉ sources p u n h ∧
      LinftySVP.Algorithm.bits z ≤ max w b

theorem safe_read {q : ℕ} {z : ℤ} (lay : Layout W p u n h)
    (mem : q ∈ sources p u n h) (value : m q = z)
    (width : LinftySVP.Algorithm.bits z ≤ max u.size (max w b)) :
    Safe W p u n h w b m (.read q z) :=
  ⟨(lay.src mem).1, (lay.src mem).2, mem, Finset.disjoint_left.mp lay.separate mem,
    value, width⟩

theorem safe_write {q : ℕ} {z : ℤ} (lay : Layout W p u n h)
    (mem : q ∈ outputs p n h) (width : LinftySVP.Algorithm.bits z ≤ max w b) :
    Safe W p u n h w b m (.write q z) :=
  ⟨(lay.dst mem).1, (lay.dst mem).2, mem, Finset.disjoint_right.mp lay.separate mem, width⟩

theorem hit_safe (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (fit : Widths w b X R) (i : Fin hs.length) :
    ∀ a ∈ hitIO p X R D i.val (hs.get i), Safe W p u n hs.length w b m a := by
  let t := hs.get i
  have idRead {q : ℕ} {l : Fin u} (low : p.hits ≤ q) (high : q < p.hits+3*hs.length)
      (val : m q = (l.val : ℤ)) : Safe W p u n hs.length w b m (.read q l.val) :=
    safe_read lay (mem_sources.mpr (Or.inr (Or.inr ⟨low, high⟩))) val
      ((Nat.size_le_size l.isLt.le).trans (le_max_left _ _))
  have coeff (l : Fin u) (j : Fin n) :
      Safe W p u n hs.length w b m (.read (p.x+l.val*n+j.val) (X l j)) :=
    safe_read lay (Finset.mem_union_left _ (Finset.mem_union_left _ (Edge.row_mem p.x l j)))
      (data.table l j) ((fit.coeff l j).trans (by omega))
  obtain ⟨trig, left, right⟩ := data.read i
  obtain ⟨rowFit, routeFit⟩ := fit.outputs (t := t) D
  rw [hitIO, List.forall_mem_append]
  constructor
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨idRead (by omega) (by omega) trig, idRead (by omega) (by omega) left,
      idRead (by omega) (by omega) right,
      safe_read lay (mem_sources.mpr (Or.inr (Or.inl ⟨Nat.le_add_right ..,
        Nat.add_lt_add_left t.1.isLt _⟩))) (data.paths t.1) ((fit.path t.1).trans (by omega)),
      safe_write lay (Finset.mem_union_right _ (out_route p i)) (routeFit.trans (le_max_right _ _))⟩
  · intro a ha
    obtain ⟨j, _, mem⟩ := List.mem_flatMap.mp ha
    simp only [coordinateIO, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact coeff _ _
    · exact coeff _ _
    · exact safe_write lay (Finset.mem_union_left _ (Edge.row_mem p.outX i j))
        ((rowFit j).trans (le_max_left _ _))

/-- Accounting for access by actual hit, including the case when several
occurrences have equal data or refer to the very same input address. -/
def Allowed (W : Window) (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D w b : ℕ) (m : Mem) (op : Option Access) : Prop :=
  ∀ a, op = some a → Safe W p u n hs.length w b m a ∧
    ∃ i : Fin hs.length, a ∈ hitIO p X R D i.val (hs.get i)

theorem schedule_allowed (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (fit : Widths w b X R) :
    ∀ op ∈ schedule p X R hs D, Allowed W p X R hs D w b m op := by
  intro op mem a eq
  have occ : a ∈ (schedule p X R hs D).filterMap id :=
    List.mem_filterMap.mpr ⟨op, mem, eq⟩
  rw [schedule_order] at occ
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp occ
  exact ⟨hit_safe lay data fit i a hi, i, hi⟩

/-- Every supported prefix state, including any placement in a larger caller. -/
theorem indirect_safe (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (pos : 0 < D) (fit : Widths w b X R) (wide : payload w b D ≤ W.width)
    (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (hm : s.mem = m)
    (live : s.halted = false) (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc)) :
    ∀ j < ticks n hs.length, ∀ v ∈ (LinftySVP.Algorithm.run P j s).support,
      Allowed W p X R hs D w b m (indirect v.mem P[v.pc]?) := by
  obtain ⟨_, path, _⟩ := emitPairs_exact lay data pos fit wide
  intro j hj v hv
  have lt : j < (schedule p X R hs D).length := by rw [path.length]; exact hj
  rw [path.observed P s hm live code j lt v hv]
  exact schedule_allowed lay data fit _ (List.getElem_mem lt)

#print axioms indirect_safe

end CVPRelease.EmitPairs
