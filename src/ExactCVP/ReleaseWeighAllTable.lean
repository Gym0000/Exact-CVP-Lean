import ExactCVP.ReleaseWeighAllStore

/-!
# Materializing the integer table

One minimum scan is followed by one forward pass invoking the actual row text.
The clobber list accounts for the complete Gaussian scratch bank.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

def fillText : Text := scan weightStep

/-- Fixed physical text taking a score array, a scale, and a precision. -/
def text : Text := .seq minimumText fillText

theorem text_clean : coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 164 := rfl

def fillWrites (d N : ℕ) := walkWrites ∪ stepWrites d N

def writes (d N : ℕ) := minWrites ∪ fillWrites d N

@[simp] theorem mem_writes {k d N : ℕ} : k ∈ writes d N ↔
    k = 256 ∨ (20 ≤ k ∧ k < 37) ∨ (47 ≤ k ∧ k < 49) ∨
    (200 ≤ k ∧ k < 204) ∨ (211 ≤ k ∧ k < 217) ∨ (d ≤ k ∧ k < d+N) := by
  simp only [writes, fillWrites, Finset.mem_union, mem_minWrites, mem_walkWrites, mem_stepWrites]
  omega

/-- Worst case including both failed tests and all loop transfers. -/
def ticks (N b : ℕ) := N * (201*b + 562) + 12

theorem ticks_eq (N b : ℕ) : ticks N b = (18*N+6) + scanCost N (201*b+534) := by
  unfold ticks scanCost
  ring

variable {W : Window} {m u : Memory} {N a d b w t : ℕ} {v : Fin N → Fraction} {Q : Fraction}

/-- Entry data, observed minimum and the complete table are simultaneously resident. -/
structure Result (a d b : ℕ) (v : Fin N → Fraction) (hN : 0 < N) (Q : Fraction) (m : Memory) : Prop where
  inputs : Inputs m a d b v Q
  best : Observed v hN m
  cell : ∀ i : Fin N, m (d+i.val) = (lookup (build (values v) hN Q.value b) i : ℤ)

theorem Inputs.frame (input : Inputs m a d b v Q) (s : Layout W a d N)
    (fr : SameOutside (writes d N) m u) : Inputs u a d b v Q := by
  have hd := s.dst
  have high := s.high
  have sep := s.separated
  unfold apart at sep
  have bank (k : ℕ) (ok : k = 210 ∨ 217 ≤ k ∧ k ≤ 223) : k ∉ writes d N := by
    rw [mem_writes]
    omega
  have same (k : ℕ) (lo : a ≤ k) (hi : k < a+2*N) : u k = m k := by
    apply fr
    rw [mem_writes]
    omega
  refine ⟨?_, input.toParams.frame fr (bank _ (by decide)) (bank _ (by decide))
    (bank _ (by decide)) (bank _ (by decide))⟩
  exact ⟨(fr 220 (bank _ (by decide))).trans input.base,
    (fr 221 (bank _ (by decide))).trans input.count,
    fun i => (same _ (by omega) (by omega)).trans (input.num i),
    fun i => (same _ (by omega) (by omega)).trans (input.den i)⟩

section Pass

variable (s : Layout W a d N) (wide : width w t b ≤ (W.env 0).width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b)

include s wide hQ hv ht hb

theorem weight_round (j : Fin N) (eq : (v j).value = minimum (values v) hN)
    (i : Fin N) (idx : m 33 = (i.val : ℤ)) (score : Score (v i) m)
    (inv : FillInv (build (values v) hN Q.value b) d b (v j) Q i.val m) :
    Runs W weightStep m (201*b+534) (stepWrites d N)
      (FillInv (build (values v) hN Q.value b) d b (v j) Q (i.val+1)) := by
  have args : Fields m b (v i) (v j) Q :=
    ⟨inv.params.precision, score.num, score.den, inv.best.num, inv.best.den,
      inv.params.scaleNum, inv.params.scaleDen⟩
  have exactRow := raw_row_exact s.toSegment.room wide hN hQ i (hv i) (hv j) ht hb eq args
  have call : Runs W rowText m (201*b+532) rowWrites
      (fun z => z 20 = (lookup (build (values v) hN Q.value b) i : ℤ)) := by
    apply exactRow.runs.mono (Finset.Subset.refl _) _ (fun _ _ out => out)
    have bound := GaussRAM.steps_le b (rowNum (v i) (v j) Q) (rowDen (v i) (v j) Q)
    unfold GaussRAM.ticks at bound
    omega
  have work : Runs W weightStep m (201*b+534) (stepWrites d N)
      (Filled (build (values v) hN Q.value b) d (i.val+1)) := by
    have row : Runs W rowText m (201*b+532) (stepWrites d N)
        (fun z => z 20 = (lookup (build (values v) hN Q.value b) i : ℤ) ∧ SameOutside rowWrites m z) :=
      call.mono Finset.subset_union_left le_rfl (fun _ fr value => ⟨value, fr⟩)
    apply row.seq_same (j := 2)
    rintro u _ ⟨value, fr⟩
    have dest := (fr 222 (by simp [IntegerTable.rowWrites])).trans inv.params.destination
    have index := (fr 33 (by simp [IntegerTable.rowWrites])).trans idx
    apply publish_run s i dest index (inv.filled.after_row s.dst fr) value
    rw [value]
    have := (width_small w t b).trans wide
    exact (IntegerTable.lookup_size (values v) hN Q.value b hQ i).trans (by omega)
  exact work.result fun _ f out => inv.step s.dst f out

/-- Second pass with the minimum in the two machine registers. -/
theorem fill_run (input : Inputs m a d b v Q) (best : Observed v hN m) :
    Runs W fillText m (scanCost N (201*b+534)) (fillWrites d N) (Result a d b v hN Q) := by
  obtain ⟨j, best, eq⟩ := best
  have init : FillInv (build (values v) hN Q.value b) d b (v j) Q 0 m :=
    ⟨input.toParams, best, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  have small := (width_small w t b).trans wide
  have pass := scan_run (k := 201*b+534) (body := weightStep) s.toSegment input.toSource
    (fun i => (hv i).trans (by omega)) s.preserves init (fill_stable _ s.dst _ _ _)
    (fun i _ => weight_round s wide hN hQ hv ht hb j eq i)
  apply pass.result
  rintro u fr ⟨_, final⟩
  exact ⟨input.frame s (fr.mono Finset.subset_union_right), ⟨j, final.best, eq⟩,
    fun i => final.filled i i.isLt⟩

/-- Both passes on the same memory, from arbitrary old output and scratch words. -/
theorem runs (input : Inputs m a d b v Q) :
    Runs W text m (ticks N b) (writes d N) (Result a d b v hN Q) := by
  have small := (width_small w t b).trans wide
  have first := minimum_run s.toSegment input.toSource hN hv (by omega)
  rw [ticks_eq]
  apply first.seq
  rintro u fr ⟨src, best⟩
  have params := input.toParams.frame fr (by simp) (by simp) (by simp) (by simp)
  exact fill_run s wide hN hQ hv ht hb ⟨src, params⟩ best

end Pass

#print axioms text
#print axioms ticks
#print axioms text_clean
#print axioms text_size
#print axioms weight_round
#print axioms fill_run
#print axioms runs

end CVPRelease.WeighAll
