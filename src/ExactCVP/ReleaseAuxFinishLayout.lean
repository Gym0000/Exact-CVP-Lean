import ExactCVP.ReleaseAuxFinishBlock

/-! The score data and the eight memory cells retained across the forest.
The score representation and all addresses are independent of the raw count. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)


/-- A fixed instance of the current scoring problem. Its scalar rank is the
original rank, even for a projection with no columns. -/
structure Problem (m l : ℕ) where
  matrix : ℕ
  target : ℕ
  c : TabSelect.Scalars
  X : Split.IntTable m l
  y : Fin m → ℤ
  A : Basis m l
  t : Fin m → ℚ
  qSq : ℚ
  rep : TabSelect.Represents c X y A t qSq

/-- Preserved part of the outer call frame. -/
structure Kept (F : ℕ) (s v : Memory) : Prop where
  stable : ∀ i, 150 ≤ i → i < 160 → v i = s i
  old : ∀ i, 256 < i → i < F → v i = s i

variable {m l i F G : ℕ} {s v u : Memory}

theorem Kept.trans (a : Kept F s v) (b : Kept G v u) (le : F ≤ G) : Kept F s u :=
  ⟨fun j lo hi => (b.stable j lo hi).trans (a.stable j lo hi),
   fun j lo hi => (b.old j lo (hi.trans_le le)).trans (a.old j lo hi)⟩

theorem kept_ready {t : Batch} {a : State} {step left : ℕ} {xs : List t.Row}
    (h : ForestLoop.Ready t s step left xs a) : Kept t.base s a.mem :=
  ⟨fun j lo hi => h.frame.fixed j (by omega) hi, h.frame.old⟩

namespace Problem

variable (D : Problem m l)

def bases (raw free : ℕ) : TabAllocate.Bases := ⟨raw,D.matrix,D.target,free⟩
def fields : List ℤ := [m,l,D.matrix,D.target,D.c.n₀,D.c.e,D.c.b,D.c.q]
def width (xs : List (Coeff l)) := TabSelect.dataWidth D.c D.X D.y xs
noncomputable def select (xs : List (Coeff l)) := TabSelect.answer D.c D.A D.t D.qSq xs

/-- The matrix and target may share cells if their values agree. -/
structure Sources (F : ℕ) (s : Memory) : Prop where
  matrixHigh : 265 ≤ D.matrix
  targetHigh : 265 ≤ D.target
  matrixEnd : D.matrix + m*l ≤ F
  targetEnd : D.target + m ≤ F
  matrix : TableAt s D.matrix D.X
  target : RowAt s D.target D.y

structure Saved (F : ℕ) (s : Memory) : Prop extends D.Sources F s where
  block : WordsAt s F D.fields

variable {D}

theorem Sources.high (h : D.Sources F s) : 265 ≤ F :=
  h.targetHigh.trans ((Nat.le_add_right ..).trans h.targetEnd)

theorem Sources.keep (h : D.Sources F s)
    (fr : ∀ j, 256 < j → j < F → v j = s j) : D.Sources F v := by
  refine ⟨h.matrixHigh,h.targetHigh,h.matrixEnd,h.targetEnd,?_,?_⟩
  · intro j k
    have inRow := mem_rg.mp (Edge.row_mem D.matrix j k)
    have := h.matrixHigh
    exact (fr _ (by omega) (inRow.2.trans_le h.matrixEnd)).trans (h.matrix j k)
  · intro j
    have := h.targetHigh
    have := h.targetEnd
    exact (fr (D.target+j.val) (by omega) (by omega)).trans (h.target j)

theorem Saved.keep (h : D.Saved F s) (le : F+8 ≤ G) (fr : Kept G s v) : D.Saved F v := by
  refine ⟨h.toSources.keep (fun j lo up => fr.old _ lo (by omega)), ?_⟩
  intro j
  have := h.high
  have hj : j.val < 8 := j.isLt
  exact (fr.old _ (by omega) (by omega)).trans (h.block j)

theorem bank_iff {raw free : ℕ} :
    TabAllocate.Durable (D.bases raw free) D.c m l s ↔ WordsAt s 140 D.fields := by
  simp only [fields, wordsAt_cons, wordsAt_nil, and_true, bases]
  constructor
  · intro h
    exact ⟨h.ambient,h.stride,h.matrix,h.target,h.rank,h.scale,h.numerator,h.denominator⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩

theorem copy_fields (h : WordsAt s F D.fields)
    (cp : ∀ i < 8, v (G+i) = s (F+i)) : WordsAt v G D.fields :=
  fun j => (cp j.val j.isLt).trans (h j)

theorem fields_fit {W : Window} {w : ℕ} {xs : List (Coeff l)}
    (src : D.Sources F s) (port : WordsAt v G D.fields)
    (last : F ≤ W.hi) (stride : addressBits l ≤ (W.env 0).width)
    (fit : TabSelect.Bounds D.c D.X D.y xs w) (data : w ≤ (W.env 0).width) :
    ∀ i < 8, bits (v (G+i)) ≤ (W.env 0).width := by
  intro j hj
  rw [wordsAt_get port j hj]
  have he := src.targetEnd
  have hm := src.matrixEnd
  interval_cases j
  · exact address_word (i := m) (by omega)
  · exact stride
  · exact address_word (i := D.matrix) (by omega)
  · exact address_word (i := D.target) (by omega)
  · exact fit.rank.trans data
  · exact fit.scale.trans data
  · exact fit.numerator.trans data
  · exact fit.denominator.trans data

end Problem

variable {t : Batch} {D : Problem m t.n} {step : ℕ} {a : State} {xs : List t.Row}

theorem count_le (r : ForestLoop.Ready t s step 0 xs a) : xs.length ≤ t.slots :=
  (Nat.le_add_right ..).trans r.room

theorem base_le (r : ForestLoop.Ready t s step 0 xs a) : t.base ≤ cursor a :=
  (Nat.le_add_right ..).trans r.low

theorem below (r : ForestLoop.Ready t s step 0 xs a) (src : D.Sources (t.base-8) s) :
    TabAllocate.Below (D.bases t.base (cursor a)) m t.n xs.length := by
  have le := (Nat.sub_le t.base 8).trans (base_le r)
  exact ⟨r.high,src.matrixHigh,src.targetHigh,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (count_le r)) _).trans r.low,
    src.matrixEnd.trans le,src.targetEnd.trans le⟩

/-- The return reads the actual word in 118. The entry hypothesis on
the metadata concerns the pre-loop memory only. -/
theorem refill (r : ForestLoop.Ready t s step 0 xs a) (record : D.Saved (t.base-8) s) :
    ∃ v, Checked (TabAllocate.window (cursor a) m t.n xs.length (D.width xs))
        restore a.mem v 24 (touched 140 8) ∧
      TabAllocate.Input (D.bases t.base (cursor a)) D.c D.X D.y xs v ∧
      AppendRoots.Controller t.base 0 xs v := by
  let W := TabAllocate.window (cursor a) m t.n xs.length (D.width xs)
  have hi := r.high
  have eq : t.base-8+8 = t.base := by omega
  have bound : t.base-8+8 ≤ W.hi := by
    change _ ≤ TabAllocate.top _ _ _
    rw [eq, TabAllocate.top_eq]
    exact (base_le r).trans (Nat.le_add_right ..)
  have saved := record.keep eq.le (kept_ready r)
  have data : D.width xs ≤ (W.env 0).width := by
    rw [show W = TabAllocate.window _ _ _ _ _ from rfl, TabAllocate.window, TabSelect.window_width]
    unfold TabSelect.wordBound
    omega
  have fit := Problem.fields_fit saved.toSources saved.block
    ((Nat.le_add_right ..).trans bound) (TabAllocate.stride_width ..) (TabSelect.bounds_data ..) data
  obtain ⟨v, run, cp⟩ := restore_exact (by omega) bound (by rw [eq]; exact r.control.ptr) fit
  have sources := saved.toSources.keep (v := v) fun j lo _ =>
    run.frame j (by simp only [touched,Finset.mem_insert,mem_rg]; omega)
  have ctrl := r.control.keep (v := v)
    (fun j lo up => run.frame j (by simp only [touched,Finset.mem_insert,mem_rg]; omega))
    (fun j lo _ => run.frame j (by simp only [touched,Finset.mem_insert,mem_rg]; omega))
  exact ⟨v,run,TabAllocate.of_controller ctrl (Problem.bank_iff.mpr
    (Problem.copy_fields saved.block cp)) ((run.frame 113 (by decide)).trans r.header.free)
    sources.matrix sources.target, ctrl⟩

#print axioms Problem.fields
#print axioms Problem.width
#print axioms below
#print axioms refill
end CVPRelease.AuxFinish
