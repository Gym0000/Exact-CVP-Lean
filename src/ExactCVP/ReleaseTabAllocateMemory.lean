import ExactCVP.ReleaseTabAllocateSpace

/-! Entry from signed memory alone, the forest controller, and a Gram cut. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a z : State} {j : ℕ}

theorem read_length (a : Ports D c m l u s) : (AppendRoots.readback l s).length = u := by
  simp only [AppendRoots.readback, List.length_ofFn, a.count, Int.toNat_natCast]

/-- All data are read at the supplied addresses, using the actual count
rather than an allocation size. -/
theorem input_view (a : Ports D c m l u s) :
    Input D c (Edge.tableView s D.matrix m l) (Edge.rowView s D.target m)
      (AppendRoots.readback l s) s := by
  refine ⟨by rw [read_length a]; exact a, fun _ _ => rfl, fun _ => rfl, ?_⟩
  intro i d
  rw [List.get_eq_getElem]
  unfold AppendRoots.readback at i ⊢
  rw [List.getElem_ofFn]
  simp only [a.raw, Int.toNat_natCast]

theorem from_memory (h : Below D m l u) (ports : Ports D c m l u a.mem)
    (he : 0 < c.e) (hq : 0 < c.q)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    let X := Edge.tableView a.mem D.matrix m l
    let y := Edge.rowView a.mem D.target m
    let xs := AppendRoots.readback l a.mem
    let A := QueryRAM.rational X c.e
    let t := fun i => (y i : ℚ) / c.e
    let qSq := (c.b : ℚ) / c.q
    ∃ z j, Execution P D c X y A t qSq xs a z j ∧
      TrimRAM.readRows l z.mem = select (score A t) (margin c.n₀ qSq) xs ∧
      z.mem 113 = (top D.free u l : ℤ) ∧ z.mem 218 = (output D.free u l : ℤ) ∧
      z.time ≤ a.time + timeBound D.free a.pc m l u (dataWidth c X y xs) := by
  intro X y xs A t qSq
  have rep : Represents c X y A t qSq := by
    refine ⟨he, QueryRAM.rational_rep X he, fun i => ?_, hq, rfl⟩
    exact (mul_div_cancel₀ _ (show (c.e : ℚ) ≠ 0 by exact_mod_cast he.ne')).symm
  have len : xs.length = u := read_length ports
  have below : Below D m l xs.length := by rw [len]; exact h
  obtain ⟨z, j, e⟩ := placed below (input_view ports) rep live code
  refine ⟨z, j, e, e.value.read, ?_, ?_, ?_⟩
  · rw [← len]; exact e.value.free
  · rw [← len]; exact e.value.out
  · rw [← len]; exact e.time

theorem of_controller {left : ℕ} (ctrl : AppendRoots.Controller D.raw left xs s)
    (d : Durable D c m l s) (free : s 113 = (D.free : ℤ))
    (mat : TableAt s D.matrix X) (tgt : RowAt s D.target y) :
    Input D c X y xs s :=
  ⟨⟨d, free, ctrl.stored, ctrl.ptr⟩, mat, tgt, ctrl.table⟩

theorem Execution.controller (e : Execution P D c X y A t qSq xs a z j)
    (h : Below D m l xs.length) {left : ℕ} (ctrl : AppendRoots.Controller D.raw left xs a.mem)
    {i : ℕ} (le : i ≤ j) {b : State} (mem : b ∈ (run P i a).support) :
    AppendRoots.Controller D.raw left xs b.mem := by
  have fr := e.saved _ le _ mem
  refine ctrl.keep (fun q lo hi => fr.bank q (by omega) (by omega) (by omega)) ?_
  intro q lo hi
  exact fr.before q (ctrl.high.trans_le lo) (hi.trans_le h.rawEnd)

/-- The final controller is accepted directly and remains a valid
chronological readback through every prefix of the selection. -/
theorem after_controller (h : Below D m l xs.length)
    (ctrl : AppendRoots.Controller D.raw 0 xs a.mem) (d : Durable D c m l a.mem)
    (free : a.mem 113 = (D.free : ℤ)) (mat : TableAt a.mem D.matrix X)
    (tgt : RowAt a.mem D.target y) (rep : Represents c X y A t qSq)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    ∃ z j, Execution P D c X y A t qSq xs a z j ∧
      (∀ i ≤ j, ∀ v ∈ (run P i a).support, AppendRoots.Controller D.raw 0 xs v.mem) ∧
      TrimRAM.readRows l z.mem = select (score A t) (margin c.n₀ qSq)
        (AppendRoots.readback l a.mem) := by
  obtain ⟨z, j, e⟩ := placed h (of_controller ctrl d free mat tgt) rep live code
  exact ⟨z, j, e, fun _ le _ mem => e.controller h ctrl le mem, by rw [ctrl.read]; exact e.value.read⟩

/-- Specialization to the exact fraction-free rebasing and projection.
The cut may equal the entire rank. The original rank remains independent
of the current stride. -/
theorem projected_placed {n k n₀ : ℕ} {M : GramCore.Data m n} {v : GramCore.Column m}
    {e b q : ℤ} {A : Basis m n} {roots : List (Coeff (n-k))}
    (gram : GramRebase.Represents M v e A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ n) (hq : 0 < q) (h : Below D m (n-k) roots.length)
    (input : Input D ⟨n₀, GramRebase.scale M v e k, b, q⟩ (GramRebase.projected M v k)
      (GramCore.run M v k).target roots a.mem)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    let c : Scalars := ⟨n₀, GramRebase.scale M v e k, b, q⟩
    let X := GramRebase.projected M v k
    let y := (GramCore.run M v k).target
    let U := Projector.image A k
    let T := RationalChart.projectOff A k t
    let zs := select (score U T) (margin n₀ ((b : ℚ)/q)) roots
    ∃ z j, Execution P D c X y U T ((b : ℚ)/q) roots a z j ∧
      z.mem 41 = (zs.length : ℤ) ∧ TrimRAM.readRows (n-k) z.mem = zs ∧
      TableAt z.mem (output D.free roots.length (n-k)) zs.get ∧
      z.mem 113 = (top D.free roots.length (n-k) : ℤ) := by
  obtain ⟨z, j, ex⟩ := placed h input (TabSelect.of_cut gram full hk n₀ b q hq) live code
  exact ⟨z, j, ex, ex.value.count, ex.value.read, ex.value.cells, ex.value.free⟩

#print axioms input_view
#print axioms from_memory
#print axioms of_controller
#print axioms Execution.controller
#print axioms after_controller
#print axioms projected_placed

end CVPRelease.TabAllocate
