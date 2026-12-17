import ExactCVP.ReleaseTabAllocateBlocks

/-! Transport of the actual arrays into the general selector interface. -/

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

theorem Durable.keep (h : Durable D c m l s)
    (fr : ∀ i, 140 ≤ i → i ≤ 147 → v i = s i) : Durable D c m l v :=
  ⟨(fr _ (by decide) (by decide)).trans h.ambient, (fr _ (by decide) (by decide)).trans h.stride,
    (fr _ (by decide) (by decide)).trans h.matrix, (fr _ (by decide) (by decide)).trans h.target,
    (fr _ (by decide) (by decide)).trans h.rank, (fr _ (by decide) (by decide)).trans h.scale,
    (fr _ (by decide) (by decide)).trans h.numerator,
    (fr _ (by decide) (by decide)).trans h.denominator⟩

theorem Ports.after_raw (h : Ports D c m l u s) (fr : SameOutside rawWrites s v) :
    Ports D c m l u v := by
  refine ⟨h.durable.keep ?_, (fr _ (by decide)).trans h.free,
    (fr _ (by decide)).trans h.count, (fr _ (by decide)).trans h.raw⟩
  intro i lo hi
  apply fr
  simp only [rawWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem ExactRun.join {W : Window} {a b : Text} {z : Memory} {i j : ℕ} {E G : Finset ℕ}
    (first : Edge.ExactRun W a s v i E) (next : Edge.ExactRun W b v z j G) :
    Edge.ExactRun W (.seq a b) s z (i+j) (E ∪ G) :=
  (first.enlarge Finset.subset_union_left).seq (next.enlarge Finset.subset_union_right)

/-- In particular, no high word, including any unused capacity preceding
the frontier, is touched while the port conversion runs. -/
theorem prepare_exact (h : Below D m l xs.length) (a : Input D c X y xs s)
    (fit : TabSelect.Bounds c X y xs w) :
    ∃ v, Edge.ExactRun (window D.free m l xs.length w) prepare s v 20 prepWrites ∧
      TabSelect.Input (buffers D xs.length l) c X y xs v ∧
      v 113 = (top D.free xs.length l : ℤ) ∧ v 213 = ((xs.length*l : ℕ) : ℤ) := by
  obtain ⟨b, first, raw⟩ := raw_exact h a.ports w
  have ports := a.ports.after_raw first.frame
  obtain ⟨d, second, sp⟩ := space_exact h ports raw w
  have keep : Durable D c m l d := ports.durable.keep fun i lo hi => second.frame i (by
    simp only [spaceWrites, Finset.mem_insert, Finset.mem_singleton]
    omega)
  obtain ⟨z, third, ex⟩ := data_exact h keep ((second.frame _ (by decide)).trans raw.one) sp fit
  have tail := ExactRun.join second third
  have path : Edge.ExactRun (window D.free m l xs.length w) prepare s z 20 prepWrites :=
    ExactRun.join first tail
  have high (i : ℕ) (hi : 265 ≤ i) : z i = s i :=
    path.frame _ (by rw [mem_prepWrites]; omega)
  refine ⟨z, path, ⟨⟨ex, (tail.frame _ (by decide)).trans raw.raw,
    (tail.frame _ (by decide)).trans raw.count, (tail.frame _ (by decide)).trans raw.stride,
    (tail.frame _ (by decide)).trans raw.keys, (tail.frame _ (by decide)).trans raw.marks,
    (tail.frame _ (by decide)).trans raw.ids, (tail.frame _ (by decide)).trans raw.dest⟩,
    ?_, ?_, ?_⟩, (third.frame _ (by decide)).trans sp.free,
    (third.frame _ (by decide)).trans sp.product⟩
  · intro i j
    have := h.matrixHigh
    exact (high _ (by simp only [buffers]; omega)).trans (a.matrix i j)
  · intro i
    have := h.targetHigh
    exact (high _ (by simp only [buffers]; omega)).trans (a.target i)
  · intro i j
    have := h.rawHigh
    exact (high _ (by simp only [buffers]; omega)).trans (a.rows i j)

#print axioms Durable.keep
#print axioms ExactRun.join
#print axioms prepare_exact

end CVPRelease.TabAllocate
