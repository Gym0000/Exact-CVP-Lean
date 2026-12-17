import ExactCVP.ReleasePublicCopyPlaced

/-!
# A physical encoder followed by a shared public return

The encoder may read its input from cells later overwritten by the public
copy. Only the high buffer has to be separate from both the input array and
the final reply. No preservation of the array after the copy is required.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

/-- The returning part of an encoder followed by the public copy. -/
def combined (t : Text) : Text := .seq t copy

/-- The encoder is placed at the caller's PC and the copy at its actual exit. -/
def link (t : Text) (pc : ℕ) : Program :=
  OutStream.code t pc ++ code (pc+(lowered t).size)

def answerCode := link OutStream.answer
def failureCode := link OutStream.failure

/-- The same encoder and copy are available in the structured library. -/
theorem link_eq (t : Text) (pc : ℕ) :
    link t pc = fragment ctl (lowered (combined t)) pc ++ [.halt] := by
  change _ = fragment ctl (.seq (lowered t) (lowered copy)) pc ++ [.halt]
  rw [fragment_seq, List.append_assoc]
  rfl

theorem link_length (t : Text) (pc : ℕ) : (link t pc).length = (lowered t).size + 58 := by
  rw [link, List.length_append, OutStream.code_length, code_length]

theorem answer_length (pc : ℕ) : (answerCode pc).length = 112 := by
  rw [answerCode, link_length]
  rfl

theorem failure_length (pc : ℕ) : (failureCode pc).length = 63 := by
  rw [failureCode, link_length]
  rfl

def totalWrites (p L : ℕ) := OutStream.writes p (1+L) ∪ writes L

/-- The two phases can use different width bounds at the same physical breakpoint. -/
def totalBudget (w : Window) (pc : ℕ) (t : Text) (j p L : ℕ) : ℕ :=
  w.unit (pc+(lowered t).size) * j + budget p (pc+(lowered t).size) L

theorem fuel_le_total (w : Window) (pc : ℕ) (t : Text) (j p L : ℕ) :
    j + ticks L + 1 ≤ totalBudget w pc t j p L := by
  have pos : 1 ≤ w.unit (pc+(lowered t).size) := by unfold Window.unit price; omega
  rw [Nat.add_assoc]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ pos) (fuel_le_budget ..)

/-- A reusable intermediate certificate, before either fragment is relocated. -/
def Stage (w : Window) (t : Text) (m : Memory) (p : ℕ) (bs : List Bool) (j : ℕ) : Prop :=
  ∃ u, Trace w (OutStream.writes p (1+bs.length)) t m u j ∧ OutStream.Result m p bs u

/-- Both actual phases, including the temporary encoded buffer, are recoverable. -/
structure Delivery (w : Window) (H : Program) (s z : State) (t : Text)
    (p : ℕ) (bs : List Bool) (j : ℕ) : Prop
    extends Halted H s z (j + ticks bs.length) (s.pc+(lowered t).size+57)
      (totalBudget w s.pc t j p bs.length) (totalWrites p bs.length) bs where
  handoff : ∃ u, OutStream.Placed w H s u t p bs j ∧ Placed H u z p bs

variable {H : Program} {s z : State} {w : Window} {p j a n k : ℕ}
  {t : Text} {m : Memory} {bs : List Bool}

theorem Stage.runs (st : Stage w t m p bs j) (ptr : m 204 = (p : ℤ))
    (sep : bs.length+1 ≤ p) (fits : p+bs.length+1 ≤ w.hi) :
    Runs w (combined t) m (j + ticks bs.length) (totalWrites p bs.length)
      (fun u => Spec.Stores u bs ∧ Spec.Stores (OutStream.bufferView p u) bs ∧
        ∀ a ≥ p+bs.length+1, u a = m a) := by
  obtain ⟨v, enc, result⟩ := st
  have h : Layout w p bs.length := ⟨result.low, sep, fits⟩
  have dest := (result.kept 204 (by decide)).trans ptr
  obtain ⟨u, move, _, stores⟩ := copy_path h dest (slice_of_stores result.stores)
  have path : Trace w (totalWrites p bs.length) (combined t) m u (j+ticks bs.length) :=
    (enc.mono Finset.subset_union_left).seq (move.toTrace.mono Finset.subset_union_right)
  have keep (i : ℕ) (hi : p ≤ i) : u i = v i := move.frame i (h.outside hi)
  have high : Spec.Stores (OutStream.bufferView p u) bs :=
    stores_of_words fun i hi => (keep (p+i) (by omega)).trans (result.read i hi)
  exact ⟨u, _, path.steps, le_rfl, ⟨stores, high,
    fun i hi => (keep i (by omega)).trans (result.unused i (by omega))⟩, path.frame, path.writes⟩

theorem Stage.deliver (st : Stage w t s.mem p bs j) (ptr : s.mem 204 = (p : ℤ))
    (sep : bs.length+1 ≤ p) (live : s.halted = false) (here : At H s.pc (link t s.pc)) :
    ∃ z, Delivery w H s z t p bs j := by
  obtain ⟨m, path, result⟩ := st
  obtain ⟨u, mem, pc, running, span⟩ := path.steps s rfl
  subst m
  unfold link at here
  have first : OutStream.Placed w H s u t p bs j :=
    ⟨pc, running live, result, path.writes H s rfl live here.left, span H live here.left⟩
  have here' : At H u.pc (code u.pc) := by
    rw [pc]
    have next := here.right
    rw [OutStream.code_length] at next
    exact next
  obtain ⟨z, done⟩ := copy_placed result.low sep ((result.kept 204 (by decide)).trans ptr)
    result.stores first.live here'
  have full := done.prepend first.run_eq (first.time_bound le_rfl le_rfl) first.targets
  rw [pc] at full
  exact ⟨z, full, u, first, done⟩

/-- The exact source and buffer intervals suffice for the array case. -/
theorem answer_stage (x : Spec.Coeff n) (srcLow : 257 < a) (dstLow : 257 < p)
    (srcHi : a+n ≤ w.hi) (dstHi : p+1+(Spec.answer x).length ≤ w.hi)
    (disj : Disjoint (rg a n) (rg p (1+(Spec.answer x).length)))
    (base : m 202 = (a : ℤ)) (count : m 203 = (n : ℤ)) (ptr : m 204 = (p : ℤ))
    (data : ∀ i, m (a+i.val) = x i) (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
    Stage w OutStream.answer m p (Spec.answer x) (OutStream.cost true (List.ofFn x)) := by
  obtain ⟨u, path, out⟩ := OutStream.encoder_trace_exact (reply := true) (xs := List.ofFn x)
    (w := w) srcLow dstLow (by rwa [List.length_ofFn]) dstHi (by rwa [List.length_ofFn])
    (OutStream.input_ofFn base count ptr data) (OutStream.widths_ofFn wide)
  exact ⟨u, path, out.toResult⟩

theorem failure_stage (lo : 257 < p) (hi : p+2 ≤ w.hi) (ptr : m 204 = (p : ℤ)) :
    Stage w OutStream.failure m p [false] 5 := by
  obtain ⟨u, path, out⟩ := OutStream.failure_trace lo hi ptr
  refine ⟨u, path.mono ?_, out⟩
  intro i hi'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
  change i ∈ OutStream.writes p 2
  rw [OutStream.mem_writes, OutStream.mem_scratch]
  omega

theorem run_answer (x : Spec.Coeff n) (layout : OutStream.Layout w true a p n k)
    (sep : (Spec.answer x).length+1 ≤ p)
    (base : s.mem 202 = (a : ℤ)) (count : s.mem 203 = (n : ℤ)) (ptr : s.mem 204 = (p : ℤ))
    (data : ∀ i, s.mem (a+i.val) = x i) (wide : ∀ i, bits (x i) ≤ k) (width : k ≤ w.width)
    (live : s.halted = false) (here : At H s.pc (answerCode s.pc)) :
    ∃ z, Delivery w H s z OutStream.answer p (Spec.answer x) (OutStream.cost true (List.ofFn x)) ∧
      Spec.CVPOutput n z.mem ∧ ¬Spec.Stores z.mem [false] := by
  have len : OutStream.Layout w true a p (List.ofFn x).length k := by
    rwa [List.length_ofFn]
  have widths := OutStream.widths_ofFn wide
  have disj := len.disjoint widths
  rw [List.length_ofFn] at disj
  have st := answer_stage x layout.srcLow layout.dstLow layout.srcHi (len.fits widths)
    disj base count ptr data (fun i => data_word ((wide i).trans width))
  obtain ⟨z, done⟩ := st.deliver ptr sep live here
  exact ⟨z, done, .inr ⟨x, done.stores⟩, Wire.stores_answer_not_failure done.stores⟩

theorem run_failure (n : ℕ) (lo : 257 < p) (hi : p+2 ≤ w.hi) (ptr : s.mem 204 = (p : ℤ))
    (live : s.halted = false) (here : At H s.pc (failureCode s.pc)) :
    ∃ z, Delivery w H s z OutStream.failure p [false] 5 ∧
      Spec.CVPOutput n z.mem ∧ ∀ x : Spec.Coeff n, ¬Spec.Stores z.mem (Spec.answer x) := by
  obtain ⟨z, done⟩ := (failure_stage lo hi ptr).deliver ptr
    (show [false].length+1 ≤ p by change 2 ≤ p; omega) live here
  exact ⟨z, done, .inl done.stores, fun _ ok => Wire.stores_answer_not_failure ok done.stores⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.answerCode
#print axioms CVPRelease.PublicCopy.failureCode
#print axioms CVPRelease.PublicCopy.Stage.runs
#print axioms CVPRelease.PublicCopy.run_answer
#print axioms CVPRelease.PublicCopy.run_failure
