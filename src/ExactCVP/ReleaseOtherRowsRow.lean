import ExactCVP.ReleaseOtherRowsStages

/-! # One complete occurrence, including correction of the actual product -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open Edge (Log Observed)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {i : Fin v}

def correctLog (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ)
    (i : Fin v) : Log :=
  Pass.correct.schedule (b.out+i.val*m) b.second (b.out+i.val*m)
    (C.image (lifted h (Y i))) C.second

def rowLog (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ)
    (i : Fin v) : Log :=
  liftLog b Y h i ++ (imageLog b C Y h i ++ correctLog b C Y h i)

theorem row_length (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (i : Fin v) : (rowLog b C Y h i).length = rowTicks m n := by
  rw [rowLog, List.length_append, lift_length, List.length_append, image_length,
    correctLog, Pass.schedule_length, rowTicks]

theorem Bounds.target (a : Bounds w C Y h) (j : Fin m) :
    bits (C.second j)+1 ≤ MatVec.sumWidth (w+2) n := by
  have := a.second j
  unfold MatVec.sumWidth
  omega

theorem Bounds.values_fit (a : Bounds w C Y h) :
    FitsTable (MatVec.sumWidth (w+2) n + 1) (values C Y h) := by
  intro i j
  have big : bits (2*C.second j) ≤ MatVec.sumWidth (w+2) n := by
    rw [two_mul]
    exact (bits_add_bound _ _ (L := bits (C.second j)) le_rfl le_rfl).trans (a.target j)
  exact bits_sub_bound _ _ (a.image i j) big

theorem Result.at_index (d : Result b C Y h z) (i : Fin v) :
    (∀ j : Fin n, z (b.rows+i.val*n+j.val) = Y i j) ∧
    (∀ j : Fin m, z (b.out+i.val*m+j.val) = C.V' h (Y i) j) :=
  ⟨d.input.rows i, d.out i⟩

theorem Result.widths (d : Result b C Y h z) (a : Bounds w C Y h) (i : Fin v) (j : Fin m) :
    bits (z (b.out+i.val*m+j.val)) ≤ MatVec.sumWidth (w+2) n+1 := by
  rw [d.out i j]
  exact a.values_fit i j

theorem correct_exact (l : Layout W b v m n) (r : Ready b C Y h i s)
    (ptr : s 214 = ((b.out+i.val*m : ℕ) : ℤ))
    (raw : RowAt s (b.out+i.val*m) (C.image (lifted h (Y i))))
    (a : Bounds w C Y h) (wide : 3*(w+2) ≤ W.width) :
    ∃ z, ExactRun W Pass.correct.text s z (Pass.ticks m) (rowWrites b m n i) ∧
      RowAt z (b.out+i.val*m) (C.V' h (Y i)) ∧
      Observed Pass.correct.text s (correctLog b C Y h i) := by
  have enough : MatVec.sumWidth (w+2) n+2 ≤ (W.env 0).width := by
    have hn : n.size ≤ addressBits W.hi := Nat.size_le_size l.shift.len
    simp only [MatVec.sumWidth, Window.env, Nat.max_zero]
    omega
  have regs : Pass.Pointers .correct (b.out+i.val*m) b.second (b.out+i.val*m) s :=
    ⟨r.regs.one, ptr, r.input.args.second, ptr⟩
  obtain ⟨z, path, out, obs⟩ := Pass.exact_run .correct (l.correct i) regs r.input.args.num
    raw r.input.second (a.image i) (fun j => (Nat.le_succ _).trans (a.target j)) enough
  have sub : Pass.writes (b.out+i.val*m) m ⊆ rowWrites b m n i :=
    Finset.union_subset_union (by decide) Finset.subset_union_right
  exact ⟨z, path.enlarge sub, out, obs⟩

/-- There is a single scratch row. The intermediate product is materialized
at the final destination before the last pass reads it back. -/
theorem row_exact (l : Layout W b v m n) (r : Ready b C Y h i s)
    (a : Bounds w C Y h) (wide : 3*(w+2) ≤ W.width) :
    ∃ z, ExactRun W rowText s z (rowTicks m n) (rowWrites b m n i) ∧
      RowAt z (b.out+i.val*m) (C.V' h (Y i)) ∧ Observed rowText s (rowLog b C Y h i) := by
  obtain ⟨t, first, liftedRow, readLog⟩ := lift_exact l r a wide
  have rt := r.keep l first.frame
  obtain ⟨u, second, ptr, raw, dotLog⟩ := image_exact l rt liftedRow a wide
  obtain ⟨z, last, out, subLog⟩ := correct_exact l (rt.keep l second.frame) ptr raw a wide
  exact ⟨z, first.seq (second.seq last), out,
    readLog.seq first (lift_length ..) (dotLog.seq second (image_length ..) subLog)⟩

#print axioms rowText
#print axioms rowLog
#print axioms row_exact
#print axioms Result.at_index
#print axioms Result.widths

end CVPRelease.OtherRows
