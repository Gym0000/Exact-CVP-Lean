import ExactCVP.ReleaseRouteKeysRAMEmit

/-! # The descending original-ID loop and the completed suffix -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open Slots (Exact)

variable {a : Table} {W : Window} {s v : Mem} {i : Fin a.u} {r p : ℕ}

theorem Layout.outside_tmp (l : Layout a W) (t : Fin a.u) :
    a.keys+t.val ∉ rg a.tmp a.n ∧ a.flags+t.val ∉ rg a.tmp a.n :=
  ⟨Finset.disjoint_right.mp l.tmpKeys (mem_column _ t),
    Finset.disjoint_right.mp l.tmpFlags (mem_column _ t)⟩

theorem Layout.outside_touch (l : Layout a W) {t : Fin a.u} (ne : i.val ≠ t.val) :
    a.keys+t.val ∉ touch a i ∧ a.flags+t.val ∉ touch a i := by
  have kh := l.keysHigh
  have fh := l.flagsHigh
  have kf : a.keys+t.val ≠ a.flags+i.val := fun eq =>
    Finset.disjoint_left.mp l.outputs (mem_column _ t) (eq.symm ▸ mem_column _ i)
  have fk : a.flags+t.val ≠ a.keys+i.val := fun eq =>
    Finset.disjoint_right.mp l.outputs (mem_column _ t) (eq.symm ▸ mem_column _ i)
  obtain ⟨k,f⟩ := l.outside_tmp t
  simp only [touch,Finset.mem_insert,mem_cell,mem_low,k,f,false_or]
  omega

theorem Written.keep (h : Written a i s) {E : Finset ℕ} (fr : SameOutside E s v)
    (skip : a.keys+i.val ∉ E ∧ a.flags+i.val ∉ E) : Written a i v :=
  ⟨(fr _ skip.1).trans h.key,(fr _ skip.2).trans h.flag⟩

theorem Written.regs (h : Written a i s) (l : Layout a W) (fr : SameOutside regs s v) :
    Written a i v := by
  have := l.keysHigh
  have := l.flagsHigh
  exact h.keep fr (by rw [mem_regs,mem_regs]; omega)

/-- At a guard, r points just beyond the next ID. Only the suffix has
a specified value. The maximum describes exactly that same suffix. -/
structure Cursor (a : Table) (r : ℕ) (s : Mem) : Prop where
  live : Live a r (a.peak r) s
  done : ∀ i : Fin a.u, r ≤ i.val → Written a i s

theorem Cursor.ctrl (h : Cursor a r s) (l : Layout a W) : Cursor a r (s.update ctl 1) := by
  have ctrl : ctl ∈ regs := by rw [mem_regs]; decide
  have fr := (SameOutside.refl regs s).update ctrl 1
  have cur := h.live
  refine ⟨⟨⟨cur.input.keep l (fr.mono regs_sub),?_,?_,?_,?_,?_⟩,?_,?_⟩,
    fun t ht => (h.done t ht).regs l fr⟩ <;>
    simp [show ctl = 256 from rfl,cur.dim,cur.width,cur.exponent,cur.power,cur.one,cur.count,cur.peak]

/-- With the smaller footprint we get a prefix guarantee even for
unwritten output cells and every previously completed cell. -/
theorem visit_exact (l : Layout a W) (h : Cursor a (i.val+1) s) :
    Exact W row s a.priceRow (touch a i) (Cursor a i.val) := by
  apply (row_exact (i := i) l h.live).mono Finset.Subset.rfl
  rintro v fr ⟨live,out⟩
  refine ⟨live,?_⟩
  intro t ht
  by_cases eq : i.val = t.val
  · exact Fin.ext eq ▸ out
  · exact (h.done t (by omega)).keep fr (l.outside_touch eq)

theorem loop_exact (l : Layout a W) (start : Live a a.u 0 s) :
    Exact W loop s (a.u*(a.priceRow+3)+3) (writes a) (Cursor a 0) := by
  have first : Cursor a a.u s := ⟨by rw [a.peak_empty]; exact start,fun t ht => by omega⟩
  have ctrl : ctl ∈ writes a := regs_sub (by rw [mem_regs]; decide)
  apply Clock.fixed (r := r[60]) l.room ctrl l.count first (fun _ _ h => h.live.count)
    (fun _ _ h => h.ctrl l)
  intro j v hj st
  exact (visit_exact (i := ⟨j,hj⟩) l st).mono touch_sub (fun _ _ out => out)

theorem row_run (l : Layout a W) (h : Cursor a (i.val+1) s) :
    Runs W row s a.priceRow (touch a i) (Cursor a i.val) :=
  (visit_exact l h).runs

theorem loop_run (l : Layout a W) (start : Live a a.u 0 s) :
    Runs W loop s (a.u*(a.priceRow+3)+3) (writes a) (Cursor a 0) :=
  (loop_exact l start).runs

end CVPRelease.RouteKeysRAM
