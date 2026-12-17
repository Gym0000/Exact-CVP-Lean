import ExactCVP.ReleaseWriter
import ExactCVP.ReleaseBoolCall
import ExactCVP.ReleaseOutStreamDecision
import ExactCVP.ReleaseOutStreamBoundary

/-!
# Physical integer-list wire encoder

* `stream` and `answer` share the fixed `fields` loop, with one occurrence of
  `Writer.writer`. `failure` writes the separate one-bit failure message.
* `encoder_bounded` uses the caller's entire reservation for its static
  allowance. `stream_runs`, `answer_runs`, `failure_runs` and `encoder_trace`
  expose tighter write sets. `partition` computes the exact unused suffix.
* `encoder_placed_of_bound` constructs a budget from the two intervals.
  `Placed.resume`, `Placed.live_at` and `Placed.preserved_at` apply in the
  original host program at any entry PC.
* `zwt_runs`, `svp_runs` and `cvp_runs` accept resident integer fields.
  `Placed.start`, `svp_install` and `zwt_call` connect these runs to guests.
* `answer_output` and `failure_output` interpret the actual words relative
  to the requested header. No instruction moves the result to address zero.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {H : Program} {s v : State} {m u : Memory} {t : Text}
  {a p n k j : ℕ} {reply : Bool} {xs : List ℤ} {bs : List Bool}

/-- A supported path cannot have halted early and then returned live. -/
theorem Placed.live_at (h : Placed w H s v t p bs j) {i : ℕ} (hi : i ≤ j)
    {z : State} (hz : z ∈ (run H i s).support) : z.halted = false := by
  by_contra wrong
  have halted : z.halted = true := Bool.eq_true_of_not_eq_false wrong
  have later : z ∈ (run H j s).support := by
    rw [← Nat.add_sub_of_le hi, run_add]
    apply (PMF.mem_support_bind_iff ..).mpr
    exact ⟨z, hz, by rw [run_halted H _ z halted]; simp⟩
  rw [h.run_eq, PMF.mem_support_pure_iff] at later
  exact wrong (later.symm ▸ h.live)

/-- Interpret physical address p+i as logical offset i in the public buffer
predicate. This observation keeps all trailing memory, even dirty slack. -/
noncomputable def bufferView (p : ℕ) (u : Memory) : Memory :=
  Finsupp.comapDomain (p + ·) u (fun _ _ _ _ eq => Nat.add_left_cancel eq)

theorem bufferView_read (p : ℕ) (u : Memory) (i : ℕ) : bufferView p u i = u (p+i) := rfl

theorem Result.stores (h : Result m p bs u) : Spec.Stores (bufferView p u) bs := by
  have head : bufferView p u 0 = (bs.length : ℤ) := h.header
  have word (i : Fin bs.length) : bufferView p u (1+i.val) = tag (bs.get i) := by
    rw [bufferView_read, ← Nat.add_assoc]
    exact h.tags i
  constructor
  · rw [WellFormedBuffer, head, Int.toNat_natCast]
    refine ⟨Int.natCast_nonneg _, fun i => ?_⟩
    rw [word i]
    cases bs.get i <;> decide
  · rw [readBits, head, Int.toNat_natCast]
    refine Eq.trans ?_ (List.ofFn_get bs)
    apply congrArg List.ofFn
    funext i
    rw [word i]
    cases bs.get i <;> decide

/-- The leading true tag and the coefficient slice at physical addresses. -/
theorem Result.success {x : Spec.Coeff n} (h : Result m p (Spec.answer x) u) :
    u (p+1) = 2 ∧ Tagged u (p+2) (encode (List.ofFn x)) ∧
    Spec.CVPOutput n (bufferView p u) := by
  refine ⟨h.tags ⟨0, by simp [Spec.answer]⟩, ?_, .inr ⟨x, h.stores⟩⟩
  intro i
  rw [show p+2+i.val = p+1+(i.val+1) by omega]
  exact h.tags i.succ

theorem capacity_stream (n k : ℕ) : capacity false n k = (2*k+2)*n+1 := by
  change 1 + 0 + (2*k+2)*n = _
  omega

theorem capacity_answer (n k : ℕ) : capacity true n k = (2*k+2)*n+2 := by
  change 1 + 1 + (2*k+2)*n = _
  omega

/-- Raw-register interface with a static write allowance and a tighter
postcondition. All preserved input words and the unused suffix are available
without inspecting the loop invariant. -/
theorem encoder_bounded (length : xs.length = n) (srcLow : 257 < a) (dstLow : 257 < p)
    (srcHi : a+n ≤ w.hi) (dstHi : p+capacity reply n k ≤ w.hi)
    (sep : Disjoint (rg a n) (rg p (capacity reply n k)))
    (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (dest : m 204 = (p : ℤ))
    (data : WordsAt m a xs) (wide : ∀ z ∈ xs, bits z ≤ k) (width : k ≤ w.width) :
    Runs w (encoder reply) m (14+26*(n*(k+1))) (allowance p (capacity reply n k))
      (fun u => Complete m a p n (message reply xs) u ∧ Input u a p xs ∧
        Spec.Stores (bufferView p u) (message reply xs) ∧
        (∀ i : ℕ, 216 ≤ i → i ≤ 255 → u i = m i) ∧
        ∀ i ∈ slack reply p xs k, u i = m i) := by
  subst n
  have layout : Layout w reply a p xs.length k := ⟨srcLow, dstLow, srcHi, dstHi, sep⟩
  have input : Input m a p xs := ⟨base, count, dest, data⟩
  have bound : Widths xs k := wide
  have incl : writes p (1+(message reply xs).length) ⊆ allowance p (capacity reply xs.length k) :=
    Finset.Subset.trans (writes_subset le_rfl (Nat.add_le_add_left (bound.fits reply) p))
      (writes_allowed ..)
  apply (encoder_runs layout input bound width).mono incl (ticks_linear ..)
  intro u _ out
  have result := out.toResult
  exact ⟨out, result.input_of_layout layout bound input, result.stores,
    fun i lo hi => result.kept i (.inr ⟨lo, hi⟩), fun i hi => result.unused i (mem_rg.mp hi).1⟩

/-- Successful reply in the caller's buffer. A zero rank has a real status
tag and no coefficient words, as shown separately by `answer_zero`. -/
theorem answer_output (x : Spec.Coeff n) (layout : Layout w true a p n k)
    (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (dest : m 204 = (p : ℤ))
    (src : ∀ i, m (a+i.val) = x i) (wide : ∀ i, bits (x i) ≤ k) (width : k ≤ w.width) :
    Runs w answer m (14+n*(26+15*k)) (writes p (1+(Spec.answer x).length))
      (fun u => Complete m a p n (Spec.answer x) u ∧ u (p+1) = 2 ∧
        Tagged u (p+2) (encode (List.ofFn x)) ∧ Spec.CVPOutput n (bufferView p u)) := by
  apply (answer_runs x layout base count dest src wide width).result
  exact fun _ _ out => ⟨out, out.toResult.success⟩

/-- The same two physical cells encode failure for every rank. -/
theorem failure_output (n : ℕ) (lo : 257 < p) (hi : p+2 ≤ w.hi) (dest : m 204 = (p : ℤ)) :
    Runs w failure m 5 {201,208,p,p+1}
      (fun u => Result m p [false] u ∧ u p = 1 ∧ u (p+1) = 1 ∧
        Spec.CVPOutput n (bufferView p u) ∧ ∀ x : Spec.Coeff n,
          ¬ Spec.Stores (bufferView p u) (Spec.answer x)) := by
  apply (failure_runs lo hi dest).result
  rintro u _ ⟨h, header, status, _⟩
  exact ⟨h, header, status, .inl h.stores, fun _ ok => Wire.stores_answer_not_failure ok h.stores⟩

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.encoder
#print axioms CVPRelease.OutStream.stream
#print axioms CVPRelease.OutStream.answer
#print axioms CVPRelease.OutStream.failure
#print axioms CVPRelease.OutStream.code
#print axioms CVPRelease.OutStream.installCode
#print axioms CVPRelease.OutStream.boolCode
#print axioms CVPRelease.OutStream.encoder_bounded
#print axioms CVPRelease.OutStream.encoder_placed_of_bound
#print axioms CVPRelease.OutStream.Placed.live_at
#print axioms CVPRelease.OutStream.Placed.preserved_at
#print axioms CVPRelease.OutStream.answer_output
#print axioms CVPRelease.OutStream.failure_output
#print axioms CVPRelease.OutStream.answer_zero
#print axioms CVPRelease.OutStream.svp_install
#print axioms CVPRelease.OutStream.zwt_call
