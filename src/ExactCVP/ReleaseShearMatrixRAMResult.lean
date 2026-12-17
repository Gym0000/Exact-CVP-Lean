import ExactCVP.ReleaseShearMatrixRAMLift

/-! # Recovering the matrix and both auxiliary arrays -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

variable {v t : Memory}

theorem after_diag (l : Layout a W) (clear : Effect (clearPlan a) s u 0)
    (diag : Effect (diagPlan a) u v 0) (i j : Fin a.n) :
    v (a.mat+pos i j) = if j = i then a.D i else 0 := by
  split
  · subst j
    exact (diag.done i (Nat.zero_le _)).1
  · rename_i ne
    have hi : pos i j < a.cells := Edge.flat_bound i j
    refine (diag.keep _ (l.high (in_square hi)) ?_).trans
      (clear.done ⟨_,hi⟩ (Nat.zero_le _)).1
    intro k
    refine ⟨?_,square_free l.md hi k.isLt⟩
    intro eq
    obtain ⟨e,f⟩ := pos_inj (i := i) (j := j) (r := k) (c := k) (Nat.add_left_cancel eq)
    exact ne (f.trans e.symm)

theorem off_cross (l : Layout a W) (lift : Effect (liftPlan a) v t 0)
    (i j : Fin a.n) (away : a.rows ≤ i.val ∨ j.val < a.rows) :
    t (a.mat+pos i j) = v (a.mat+pos i j) := by
  have hi : pos i j < a.cells := Edge.flat_bound i j
  apply lift.keep _ (l.high (in_square hi))
  intro k
  refine ⟨?_,square_free l.mb hi k.isLt⟩
  intro eq
  have e : pos i j = a.cross k := Nat.add_left_cancel eq
  rw [a.cross_eq] at e
  obtain ⟨ei,ej⟩ := pos_inj (i := i) (j := j) (r := k.divNat.castAdd a.m)
    (c := k.modNat.natAdd a.rows) e
  rw [ei,ej,Fin.val_castAdd,Fin.val_natAdd] at away
  have := k.divNat.isLt
  omega

theorem on_cross (lift : Effect (liftPlan a) v t 0) (i : Fin a.rows) (j : Fin a.m) :
    t (a.mat+pos (i.castAdd a.m) (j.natAdd a.rows)) = a.B i j ∧
    t (a.lift+i.val*a.m+j.val) = a.B i j := by
  have out := lift.done (Front.position i j) (Nat.zero_le _)
  simp only [liftPlan, a.cross_pos, a.digit_eq] at out
  have p : (Front.position i j).val = i.val*a.m+j.val := by
    change j.val+a.m*i.val = _
    rw [Nat.mul_comm, Nat.add_comm]
  rw [p, ← Nat.add_assoc a.lift] at out
  exact out

theorem recover (l : Layout a W) (clear : Effect (clearPlan a) s u 0)
    (diag : Effect (diagPlan a) u v 0) (lift : Effect (liftPlan a) v t 0) : Output a t := by
  constructor
  · intro i j
    change t (a.mat+i.val*a.n+j.val) = Shear.T a.M a.J i j
    rw [Nat.add_assoc]
    change t (a.mat+pos i j) = _
    have base (i j : Fin a.n) (away : a.rows ≤ i.val ∨ j.val < a.rows) :
        t (a.mat+pos i j) = if j = i then a.D i else 0 :=
      (off_cross l lift i j away).trans (after_diag l clear diag i j)
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · rename_i i j
      rw [base _ _ (Or.inr j.isLt)]
      simp [Request.D,Request.T]
    · rename_i i j
      rw [Shear.T_left_right]
      exact (on_cross lift i j).1
    · rename_i i j
      rw [base _ _ (Or.inr j.isLt), Shear.T_right_left]
      rw [ite_eq_right (by simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]; omega)]
    · rename_i i j
      rw [base _ _ (Or.inl (Nat.le_add_right ..))]
      simp [Request.D,Request.T]
  · intro i
    refine (lift.keep _ (l.high ((diag_legal l).right i)) ?_).trans
      (diag.done i (Nat.zero_le _)).2
    intro k
    refine ⟨(square_free l.md (a.cross_lt k) i.isLt).symm,?_⟩
    intro eq
    change a.diag+i.val = a.lift+k.val at eq
    exact Finset.disjoint_left.mp l.db (in_range i.isLt)
      (eq.symm ▸ in_range k.isLt)
  · exact fun i j => (on_cross lift i j).2

/-- Resident signed arrays, including the integral 0/1 lift. -/
structure Words (a : Request) (s : Memory) : Prop where
  matrix : WordsAt s a.mat (zm (Shear.T (Front.readMatrix a.rows a.m a.tape) a.J))
  diagonal : WordsAt s a.diag (vw (fun i => a.T i i))
  binary : WordsAt s a.lift (zm a.B)

theorem words_iff : Words a s ↔ Output a s :=
  ⟨fun w => ⟨Edge.tableAt_iff_words.mpr w.matrix, Edge.rowAt_iff_words.mpr w.diagonal,
    Edge.tableAt_iff_words.mpr w.binary⟩,
   fun o => ⟨Edge.tableAt_iff_words.mp o.matrix, Edge.rowAt_iff_words.mp o.diagonal,
    Edge.tableAt_iff_words.mp o.binary⟩⟩

theorem Output.words (o : Output a s) : Words a s := words_iff.mpr o

theorem Output.flat (o : Output a s) (i : Fin a.area) : s (a.lift+i.val) = a.digit i := by
  obtain ⟨⟨r,c⟩,e⟩ := (finProdFinEquiv (m := a.rows) (n := a.m)).surjective i
  change Front.position r c = i at e
  rw [← e, a.digit_eq]
  have p : (Front.position r c).val = r.val*a.m+c.val := RSA.RAM.Lib.Matrix.pos_eq ..
  rw [p, ← Nat.add_assoc]
  exact o.binary r c

theorem Output.widths (o : Output a s) :
    (∀ i j : Fin a.n, bits (s (a.mat+i.val*a.n+j.val)) ≤ ShearRAM.shearBits a.J) ∧
    (∀ i : Fin a.n, bits (s (a.diag+i.val)) ≤ ShearRAM.shearBits a.J) ∧
    ∀ i : Fin a.area, bits (s (a.lift+i.val)) ≤ 1 := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · rw [o.matrix i j]
    exact ShearRAM.shear_word a.M a.J i j
  · rw [o.diagonal i]
    exact ShearRAM.shear_word a.M a.J i i
  · rw [o.flat i]
    rcases a.digit_bit i with e|e <;> rw [e] <;> decide

end CVPRelease.ShearMatrixRAM

