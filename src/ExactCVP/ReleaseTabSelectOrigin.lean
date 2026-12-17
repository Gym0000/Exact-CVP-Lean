import ExactCVP.ReleaseTabSelectPipeline

/-! Composing the physical occurrence witnesses at the two ID levels. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

variable {n : ℕ}

/-- Look up a final row through the trim index and then the original
occurrence array. The latter ID is the largest input index for that row. -/
def Origins (B : Buffers) (xs zs : List (Coeff n)) (v : Memory) : Prop :=
  ∀ j : Fin zs.length, ∃ (a : Fin (distinct xs).length) (i : Fin xs.length),
    v (B.ids+j.val) = (a.val : ℤ) ∧ v (B.rows.ids+a.val) = (i.val : ℤ) ∧
    (distinct xs).get a = zs.get j ∧ xs.get i = zs.get j ∧
    (∀ h, xs.get h = zs.get j → h ≤ i) ∧
    ∀ d : Fin n, v (B.out+j.val*n+d.val) = xs.get i d

variable {B : Buffers} {c : Scalars} {p base : ℕ} {v b : Memory}
    {X : IntTable p n} {y : Fin p → ℤ} {xs zs : List (Coeff n)}
    {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ}

theorem origins_of_ids {is : List (Fin (distinct xs).length)}
    (last : ∀ a : Fin (distinct xs).length, ∃ i : Fin xs.length,
      v (B.rows.ids+a.val) = (i.val : ℤ) ∧ xs.get i = (distinct xs).get a ∧
      ∀ h, i < h → xs.get i ≠ xs.get h)
    (ids : TrimRAM.IDsAt v B.ids is) (eq : is.map (distinct xs).get = zs)
    (dense : TableAt v B.out zs.get) : Origins B xs zs v := by
  subst zs
  intro j
  have lt : j.val < is.length := by simpa using j.isLt
  let a := is[j.val]
  obtain ⟨i, source, same, later⟩ := last a
  have row : (is.map (distinct xs).get).get j = (distinct xs).get a := by
    simp only [List.get_eq_getElem, List.getElem_map, a]
  refine ⟨a, i, ids j.val lt, source, row.symm, same.trans row.symm, ?_, ?_⟩
  · intro h hit
    exact le_of_not_gt fun lt' => later h lt' (same.trans (row.symm.trans hit.symm))
  · intro d
    rw [dense j d, row, same]

theorem Result.origins (done : Result B c X y A t qSq xs v)
    (rep : Represents c X y A t qSq)
    (last : StableLast.Indexes b B.rows.ids xs.get (· ≠ ·) (distinct xs))
    (saved : ∀ a : Fin (distinct xs).length, v (B.rows.ids+a.val) = b (B.rows.ids+a.val)) :
    Origins B xs (answer c A t qSq xs) v := by
  apply origins_of_ids _ done.physical.index.ids (rep.selected B xs) done.dense
  intro a
  obtain ⟨i, id, row, late⟩ := last.read a
  exact ⟨i, (saved a).trans id, row, late⟩

theorem saved_ids {u k r : ℕ} (hi : 258 ≤ base) (hk : k ≤ u)
    (fr : SameOutside (residentWrites (adjacent base p n u) k n r) b v)
    (a : Fin k) :
    v ((adjacent base p n u).rows.ids+a.val) = b ((adjacent base p n u).rows.ids+a.val) := by
  rw [resident_writes_eq] at fr
  apply fr
  have miss : base+u*n+2*u+a.val ∉ residentRegs := fun h => by
    have := resident_low h
    omega
  simp only [adjacent, DistinctRows.adjacent, Finset.mem_union, miss, false_or, mem_rg]
  omega

theorem answer_le (c : Scalars) (A : Basis p n) (t : Fin p → ℚ)
    (qSq : ℚ) (xs : List (Coeff n)) : (answer c A t qSq xs).length ≤ xs.length :=
  (TableRows.select_sublist ..).length_le

/-- Tails are protected at every tick, and the two surviving ID arrays
can be composed to locate the original signed words of each output. -/
theorem adjacent_placed {P : Program} {a : State} (hi : 258 ≤ base)
    (h : Input (adjacent base p n xs.length) c X y xs a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    let B := adjacent base p n xs.length
    let H := top base p n xs.length
    let w := dataWidth c X y xs
    let k := (distinct xs).length
    let zs := answer c A t qSq xs
    let E := footprint B xs.length n k zs.length
    ∃ z j, Charged H (a.pc+441) p n xs.length w (rate p n w xs.length.size)
        selector P a z j (ticks p n xs.length (DedupPayload.dataWidth xs.get) k) E ∧
      Edge.ExactRun (window H p n xs.length w) selector a.mem z.mem j E ∧
      z.pc = a.pc+441 ∧ Result B c X y A t qSq xs z.mem ∧ Origins B xs zs z.mem ∧
      E.card = 51 + 3*xs.length + k*n + zs.length*n ∧
      ∀ i ≤ j, ∀ v ∈ (run P i a).support, Preserved base p n xs.length k zs.length a.mem v.mem := by
  let H := top base p n xs.length
  have lay : Allocation (window H p n xs.length (dataWidth c X y xs))
      (adjacent base p n xs.length) p n xs.length := adjacent_layout hi le_rfl
  obtain ⟨b, _, _, _, z, i, g, o, _, _, dedup, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, pc, fr, actual, path, done⟩ := pipeline lay h rep live code le_rfl
  exact ⟨z, _, path, actual, pc, done, done.origins rep dedup.last (saved_ids hi (distinct_le xs) fr),
    footprint_card hi (distinct_le xs) .., fun j hj m hm =>
      preserved hi (distinct_le xs) (answer_le ..) (path.prefixFrame j hj m hm)⟩

#print axioms origins_of_ids
#print axioms Result.origins
#print axioms adjacent_placed

end CVPRelease.TabSelect
