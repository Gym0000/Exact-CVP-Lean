import ExactCVP.ReleaseCanonRowsTrace

/-! # Readback of the exact new product, matrix and both targets -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

structure Frame (f m n : ℕ) (s z : Memory) : Prop where
  registers : ∀ i, 230 ≤ i → i ≤ 255 → z i = s i
  high : ∀ i, 257 ≤ i → i < f → z i = s i
  tail : ∀ i, zeros f m n ≤ i → z i = s i

theorem frame_of (high : 257 < f) (fr : SameOutside (writes f m n) s z) :
    Frame f m n s z := by
  have := zeros_eq f m n
  have := score_eq f m n
  constructor <;> intros <;> apply fr <;> rw [mem_writes] <;> omega

theorem Frame.clean (fr : Frame f m n s z) (cl : Guest.Clean f s) :
    Guest.Clean (zeros f m n) z := by
  intro i hi
  have := zeros_eq f m n
  have := score_eq f m n
  exact (fr.tail i hi).trans (cl i (by omega))

/-- The source copy is retained. The zero vector is already in the
untouched suffix and 224 points past that vector. -/
structure Result (f w : ℕ) (A : Basis m n) (t : Fin m → ℚ) (s z : Memory) : Prop where
  frame : Frame f m n s z
  restored : SameOutside (writes f m n \ saved) s z
  fields : WordsAt z f (Input.fields A t)
  pointers : Pointers f m n z
  stride : z 231 = (n : ℤ)
  prepared : DenomRAM.Prepared A t (score f m n) z
  table : ∀ i : Fin (m*n+m),
    z (score f m n+i.val) = DenomRAM.scaled (DenomRAM.pairs A t) i
  bound : bits (z 220) ≤ DenomRAM.workBits (m*n+m) w ∧
    ∀ i : Fin (m*n+m), bits (z (score f m n+i.val)) ≤ DenomRAM.workBits (m*n+m) w
  clean : Guest.Clean (zeros f m n) z

theorem Trace.result {b r j : Memory} (tr : Trace f w A t s b r j z)
    (h : Entry p d f w A t s) : Result f w A t s z := by
  have fr := frame_of h.highFree tr.path.frame
  have high := h.highFree
  have off := score_eq f m n
  have same (i : ℕ) (hi : i = 220 ∨ f ≤ i) : z i = j i :=
    tr.finish.frame i (by rw [finish_mem]; omega)
  have den := same 220 (by omega)
  have out := tr.written.prepared
  have eq (i : Fin (m*n+m)) : z (score f m n+i.val) = j (score f m n+i.val) :=
    same _ (by omega)
  have table (i : Fin (m*n+m)) := (eq i).trans (tr.written.table i)
  have pay := DenomRAM.payload_le (fits h.bound)
  refine ⟨fr, ?_, ?_, tr.pointers, (fr.registers 231 (by decide) (by decide)).trans h.cols,
    ⟨den.trans out.common, den.trans out.exactDen, by rw [den]; exact out.positive,
      fun a b i j => (same _ (by omega)).trans (out.matrix a b i j),
      fun i => (same _ (by omega)).trans (out.left i),
      fun i => (same _ (by omega)).trans (out.right i), out.left_zero, out.right_zero,
      by rw [den]; exact ⟨out.width.1, fun i => by rw [eq]; exact out.width.2 i⟩⟩,
    table, ?_, fr.clean h.clean⟩
  · intro i hi
    by_cases hit : i ∈ saved
    · exact tr.restored i hit
    · exact tr.path.frame i (fun e => hi (Finset.mem_sdiff.mpr ⟨e,hit⟩))
  · intro i
    have lt := i.isLt.trans_eq (Input.fields_length A t)
    have small : f+i.val < score f m n := Nat.add_lt_add_left lt _
    exact (same _ (by omega)).trans
      ((tr.call.frame _ (by rw [DenomRAM.mem_writes]; omega)).trans (tr.data i))
  · rw [den, tr.written.result]
    refine ⟨(DenomRAM.product_bits _).trans pay, fun i => ?_⟩
    rw [table]
    exact (DenomRAM.scaled_bits _ i).trans pay

/-- A downstream consumer can choose a target register statically.
Both pointers are physical even when the original target is zero. -/
structure Handoff (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (first second : ℕ)
    (z : Memory) : Prop where
  product : z 220 = (Twice.inputDen A t : ℤ)
  positive : 0 < z 220
  stride : z 231 = (n : ℤ)
  matrix : Edge.TableAt z (z 221).toNat (Twice.prepare A t t₁ t₂).matrix
  left : Edge.RowAt z (z first).toNat (Twice.prepare A t t₁ t₂).first
  right : Edge.RowAt z (z second).toNat (Twice.prepare A t t₁ t₂).second
  clean : Guest.Clean (z 224).toNat z

/-- Read the three arrays through the returned register values. -/
def read (z : ℕ → ℤ) (m n first second : ℕ) : Twice.Cleared m n :=
  ⟨fun i j => z ((z 221).toNat+i.val*(z 231).toNat+j.val),
   fun i => z ((z first).toNat+i.val), fun i => z ((z second).toNat+i.val)⟩

theorem Handoff.readback {t₁ t₂ : Fin m → ℚ} {first second : ℕ}
    (h : Handoff A t t₁ t₂ first second z) :
    read z m n first second = Twice.prepare A t t₁ t₂ := by
  unfold read
  rw [h.stride, Int.toNat_natCast]
  have mat := funext fun i => funext (h.matrix i)
  have lhs := funext h.left
  have rhs := funext h.right
  rw [mat, lhs, rhs]

namespace Result
variable (h : Result f w A t s z)
include h

theorem packed {t₁ t₂ : Fin m → ℚ} (place : Twice.Placement t t₁ t₂) :
    WordsAt z (z 221).toNat (DenomRAM.packed (Twice.prepare A t t₁ t₂)) := by
  rw [h.pointers.matrix, Int.toNat_natCast, ← DenomRAM.packed_eq place]
  exact Edge.rowAt_iff_words.mp h.table

theorem fresh : Guest.Clean (z 224).toNat z := by
  rw [h.pointers.next, Int.toNat_natCast]
  exact fun i hi => h.clean i ((Nat.le_add_right ..).trans hi)

theorem zero_row : Edge.RowAt z (z 223).toNat (0 : Fin m → ℤ) := by
  rw [h.pointers.zero, Int.toNat_natCast]
  exact fun i => h.clean _ (Nat.le_add_right ..)

theorem left : Handoff A t t 0 222 223 z := by
  refine ⟨h.prepared.common, h.prepared.positive, h.stride, ?_, ?_, ?_, h.fresh⟩
  · rw [h.pointers.matrix, Int.toNat_natCast]
    exact h.prepared.matrix _ _
  · rw [h.pointers.rhs, Int.toNat_natCast]
    exact h.prepared.left
  · rw [h.prepared.left_zero]
    exact h.zero_row

theorem right : Handoff A t 0 t 223 222 z := by
  refine ⟨h.prepared.common, h.prepared.positive, h.stride, ?_, ?_, ?_, h.fresh⟩
  · rw [h.pointers.matrix, Int.toNat_natCast]
    exact h.prepared.matrix _ _
  · rw [h.prepared.right_zero]
    exact h.zero_row
  · rw [h.pointers.rhs, Int.toNat_natCast]
    exact h.prepared.right

theorem placements {t₁ t₂ : Fin m → ℚ} (place : Twice.Placement t t₁ t₂) :
    ∃ first second, ((first = 222 ∧ second = 223) ∨ (first = 223 ∧ second = 222)) ∧
      Handoff A t t₁ t₂ first second z := by
  rcases place with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨222,223,.inl ⟨rfl,rfl⟩,h.left⟩
  · exact ⟨223,222,.inr ⟨rfl,rfl⟩,h.right⟩

end Result

theorem runs (h : Entry p d f w A t s) :
    Runs (window f m n w) text s (ticks m n) (writes f m n) (Result f w A t s) := by
  obtain ⟨_,_,_,_,tr⟩ := trace h
  exact tr.path.runs (tr.result h)

#print axioms read
#print axioms Trace.result
#print axioms Handoff.readback
#print axioms Result.placements
#print axioms runs

end CVPRelease.CanonRows
