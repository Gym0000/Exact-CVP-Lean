import ExactCVP.ReleaseOtherRowsOffsets

/-! # Physical matrix operands and intermediate stores inside MatVec -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open Chunks (Access)
variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {P : Program} {t u : State} {L : ℕ}

def imageTick (n i : ℕ) (j : Fin m) (k : ℕ) :=
  rowTick m n i ((2+Pass.ticks n) + (2 + (5 + (j.rev.val*(MatVec.rowTicks n+3)+1+k))))

def dotTick (i : ℕ) (j : Fin m) (c : Fin n) (k : ℕ) :=
  imageTick n i j (3 + (3 + (c.rev.val*(7+3)+1+k)))

theorem image_access {i : Fin v} {j : Fin m} {k : ℕ} {e : Access}
    (o : Occurs (MatVec.rowLog b.matrix b.work (b.out+i.val*m) 1
      (Matrix.of C.matrix) (lifted h (Y i)) j) k e) :
    Occurs (schedule b C Y h) (imageTick n i.val j k) e := by
  have body := Occurs.desc j (MatVec.rowLog_length b.matrix b.work (b.out+i.val*m) 1
    (Matrix.of C.matrix) (lifted h (Y i))) o
  have kernel := body.right (l := [none,none,none,none,none]) rfl
  have log := kernel.right (l := [none,none]) rfl
  exact row_access (i := i) ((log.left (correctLog b C Y h i)).right (lift_length ..))

theorem dot_access {i : Fin v} {j : Fin m} {c : Fin n} {k : ℕ} {e : Access}
    (o : Occurs (MatVec.reads (b.matrix+j.val*n) b.work (C.matrix j) (lifted h (Y i)) c) k e) :
    Occurs (schedule b C Y h) (dotTick i.val j c k) e := by
  have mul := Occurs.desc (f := MatVec.reads (b.matrix+j.val*n) b.work (C.matrix j)
    (lifted h (Y i))) (c := 7) c (fun _ => rfl) o
  have dot := mul.right (l := [none,none,none]) rfl
  apply image_access (i := i) (j := j)
  rw [MatVec.rowLog]
  exact (dot.left _).right rfl

/-- Both factors of each multiply are actual fetched words. The second
load reads the newly materialized scratch coordinate for this occurrence. -/
theorem Execution.dot_at (ex : Execution W L P t u b C Y h) (i : Fin v) (j : Fin m) (c : Fin n) :
    AtTick P t (ticks v m n) (dotTick i.val j c 3)
      (.read (b.matrix+j.val*n+c.val) (C.matrix j c)) ∧
    AtTick P t (ticks v m n) (dotTick i.val j c 4)
      (.read (b.work+c.val) (2*Y i c+h c)) :=
  ⟨Occurs.placed ex (dot_access (i := i) (j := j) (c := c) rfl),
    Occurs.placed ex (dot_access (i := i) (j := j) (c := c) rfl)⟩

def imageStoreTick (n i : ℕ) (j : Fin m) := imageTick n i j (3+(MatVec.dotTicks n+2))

theorem Execution.image_at (ex : Execution W L P t u b C Y h) (i : Fin v) (j : Fin m) :
    AtTick P t (ticks v m n) (imageStoreTick n i.val j)
      (.write (b.out+i.val*m+j.val) (C.image (lifted h (Y i)) j)) := by
  apply Occurs.placed ex
  apply image_access (i := i) (j := j)
  rw [MatVec.rowLog]
  have prod : MatVec.product 1 (Matrix.of C.matrix) (lifted h (Y i)) j =
      C.image (lifted h (Y i)) j := by
    rw [MatVec.product, LabelMaterial.image_eq, one_mul]
  rw [prod]
  exact (Occurs.right (k := 2) (r := [none,none,some (.write (b.out+i.val*m+j.val)
    (C.image (lifted h (Y i)) j))]) rfl (MatVec.dotLog_length ..)).right rfl

/-- Address reuse in the two passes is ordered. No load from an
intermediate array requires that array to be initialized on entry. -/
theorem stage_order (i : ℕ) (j : Fin m) (c : Fin n) :
    liftTick m i c 8 < dotTick i j c 4 ∧
    dotTick i j c 4 < imageStoreTick n i j ∧
    imageStoreTick n i j < correctTick n i j 2 ∧
    correctTick n i j 2 < storeTick n i j := by
  have h := Nat.mul_le_mul_right (MatVec.rowTicks n+3) j.rev.isLt
  rw [Nat.succ_mul] at h
  have := c.rev.isLt
  unfold liftTick dotTick imageStoreTick storeTick correctTick imageTick rowTick passTick
  unfold MatVec.ticks MatVec.rowTicks MatVec.dotTicks Pass.ticks at *
  omega

#print axioms Execution.dot_at
#print axioms Execution.image_at
#print axioms stage_order

end CVPRelease.OtherRows
