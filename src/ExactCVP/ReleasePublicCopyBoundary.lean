import ExactCVP.ReleasePublicCopyBounds

/-!
# Short inputs, the first loop iteration, and the two aliased words

These are physical execution theorems. All unmentioned memory, including
the first word after the source, is universally unconstrained.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run bits addressBits loadBits init WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered.Main (Text lowered Window ctl)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs)
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

open LinftySVP.Algorithm (loadBits_header)
open RSA.RAM.Lib.Compose (apart_disjoint)
open CVPBase.Encoding (encode pack_append pack_cons pack_nil Signed)

variable {H : Program} {s : State} {p : ℕ} {bs : List Bool}

theorem boundary_clocks :
    ticks 0+1 = 34 ∧ ticks 1+1 = 35 ∧ ticks 2+1 = 36 ∧ ticks 3+1 = 37 ∧
    ticks 4+1 = 38 ∧ ticks 5+1 = 47 ∧ ticks 255+1 = 2297 ∧
    ticks 256+1 = 2308 ∧ ticks 257+1 = 2317 := by decide

/-- Even the empty case loads only the header. -/
theorem empty_buffer (above : 257 < p) (ptr : s.mem 204 = (p : ℤ)) (head : s.mem p = 0)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    ∃ z, run H 34 s = PMF.pure z ∧ z.halted = true ∧ Spec.Stores z.mem [] ∧
      z.mem 0 = 0 ∧ z.mem (p+1) = s.mem (p+1) ∧
      ∀ k, ∀ u ∈ (run H k s).support, u.halted = false →
        ∀ d r, H[u.pc]? = some (.load d r) → (u.mem r).toNat = p := by
  have src : Spec.Stores (OutStream.bufferView p s.mem) [] := by
    apply stores_of_words
    rintro i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    rw [OutStream.bufferView_read, Nat.add_zero, head, loadBits_header]
    rfl
  obtain ⟨z, h⟩ := copy_placed above (by change 1 ≤ p; omega) ptr src live here
  refine ⟨z, h.run_eq, h.stopped, h.stores, (h.words 0 le_rfl).trans head,
    h.preserved h.member _ (by omega), ?_⟩
  intro k u hu running d r load
  obtain ⟨_, lo, hi⟩ := h.load_bound hu running load
  exact Nat.le_antisymm hi lo

/-- The tag at exactly 256 is restored even when it is the last tag and true. -/
theorem last_is_control (len : bs.length = 256) (ptr : s.mem 204 = 258)
    (src : Spec.Stores (OutStream.bufferView 258 s.mem) bs) (lastTag : s.mem 514 = 2)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    ∃ z, run H 2308 s = PMF.pure z ∧ z.halted = true ∧ Spec.Stores z.mem bs ∧
      z.mem 256 = 2 ∧ z.mem 204 = s.mem 462 ∧ z.mem 515 = s.mem 515 := by
  obtain ⟨z, h⟩ := copy_placed (p := 258) (by decide) (by omega) ptr src live here
  have path := h.run_eq
  rw [len] at path
  exact ⟨z, path, h.stopped, h.stores, (h.words 256 len.ge).trans lastTag,
    h.words 204 (by omega), h.preserved h.member _ (by decide)⟩

/-- Failure needs no constraints on 202, 203 or any coefficient array. -/
theorem one_failure (ptr : s.mem 204 = 258) (flag : s.mem 200 = 0)
    (live : s.halted = false) (here : At H s.pc (writebackCode s.pc)) :
    ∃ z, run H 43 s = PMF.pure z ∧ z.halted = true ∧ z.mem 0 = 1 ∧ z.mem 1 = 1 ∧
      Spec.Stores z.mem [false] ∧ (∀ x : Spec.Coeff 0, ¬Spec.Stores z.mem (Spec.answer x)) ∧
      z.mem 260 = s.mem 260 := by
  have ready := Ready.failure (w := window 258 1) (p := 258) 0 (by decide) le_rfl ptr flag
  obtain ⟨z, h⟩ := writeback_placed ready live here
  exact ⟨z, h.run_eq, h.stopped, h.header.1, (h.tags ⟨0, by decide⟩).1, h.stores,
    fun _ ok => Wire.stores_answer_not_failure ok h.stores, h.unused h.member 260 le_rfl⟩

/-- A zero-rank success can use the very same array and buffer address. -/
theorem zero_ready (x : Spec.Coeff 0) (base : s.mem 202 = 258) (count : s.mem 203 = 0)
    (ptr : s.mem 204 = 258) (flag : s.mem 200 = 1) :
    Ready (window 258 1) s.mem 258 (some x) := by
  have layout : OutStream.Layout (window 258 1) true 258 258 0 0 :=
    ⟨by decide, by decide, by decide, by decide, by simp⟩
  exact Ready.answer x layout (by decide) base count ptr flag
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) le_rfl

theorem one_success (x : Spec.Coeff 0) (base : s.mem 202 = 258) (count : s.mem 203 = 0)
    (ptr : s.mem 204 = 258) (flag : s.mem 200 = 1)
    (live : s.halted = false) (here : At H s.pc (writebackCode s.pc)) :
    ∃ z, run H 50 s = PMF.pure z ∧ z.halted = true ∧ z.mem 0 = 1 ∧ z.mem 1 = 2 ∧
      Spec.Stores z.mem (Spec.answer x) ∧ ¬Spec.Stores z.mem [false] ∧ z.mem 260 = s.mem 260 := by
  obtain ⟨z, h⟩ := writeback_placed (zero_ready x base count ptr flag) live here
  have stored : Spec.Stores z.mem (Spec.answer x) := h.stores
  change Delivery _ _ _ _ _ _ (Spec.answer x) (1 + OutStream.cost true (List.ofFn x)) at h
  rw [Wire.answer_zero, List.ofFn_zero] at h
  exact ⟨z, h.run_eq, h.stopped, h.header.1, (h.tags ⟨0, by decide⟩).1, stored,
    Wire.stores_answer_not_failure stored, h.unused h.member 260 le_rfl⟩

/-- The final negative field has a one-bit magnitude and a true sign. -/
def longVector : Spec.Coeff 127 := fun i => if i.val = 126 then -1 else 0

theorem long_fields : List.ofFn longVector = List.replicate 126 0 ++ [-1] := by
  have front : (fun i : Fin 126 => longVector i.castSucc) = fun _ => 0 := by
    funext i
    simp [longVector, i.isLt.ne]
  rw [List.ofFn_succ', front, List.ofFn_const, List.concat_eq_append]
  rfl

theorem long_reply : Spec.answer longVector =
    true :: (List.replicate 252 false ++ [true, false, true, true]) := by
  have snoc (xs : List ℤ) : encode (xs ++ [-1]) = encode xs ++ [true,false,true,true] := by
    rw [encode, List.map_append, pack_append, List.map_singleton, pack_cons, pack_nil,
      List.append_nil]
    rfl
  rw [Spec.answer, long_fields, snoc, OutStream.encode_zeros]

theorem long_length : (Spec.answer longVector).length = 257 := by
  rw [long_reply, List.length_cons, List.length_append, List.length_replicate]
  rfl

theorem long_cost : OutStream.cost true (List.ofFn longVector) = 3331 := by
  have eq := OutStream.cost_eq true (List.ofFn longVector)
  have len := long_length
  rw [Spec.answer, List.length_cons] at len
  rw [List.length_ofFn, show (OutStream.lead true).length = 1 from rfl] at eq
  omega

/-- Tight layout with all three intervals adjacent. The array starts
immediately above the last source word. Both former scratch locations
204 and 256 are overwritten, the latter with a true digit. -/
theorem long_success (base : s.mem 202 = 516) (count : s.mem 203 = 127)
    (ptr : s.mem 204 = 258) (flag : s.mem 200 = 1)
    (data : ∀ i, s.mem (516+i.val) = longVector i)
    (live : s.halted = false) (here : At H s.pc (writebackCode s.pc)) :
    ∃ z, run H 5649 s = PMF.pure z ∧ z.halted = true ∧ z.pc = s.pc+119 ∧
      Spec.Stores z.mem (Spec.answer longVector) ∧
      z.mem 0 = 257 ∧ z.mem 1 = 2 ∧ z.mem 204 = 1 ∧ z.mem 256 = 2 ∧ z.mem 257 = 2 ∧
      z.mem 258 = 257 ∧ z.mem 514 = 2 ∧ z.mem 515 = 2 ∧
      ∀ a ≥ 516, z.mem a = s.mem a := by
  let w : Window := ⟨258, 643, 1, by decide⟩
  have ready : Ready w s.mem 258 (some longVector) := by
    refine ⟨ptr, by decide, ?_, ?_, .answer _ 516 flag (by decide) (by decide) ?_ base count data ?_⟩
    · simp only [Assembly.writeback, long_length]
      decide
    · simp only [Assembly.writeback, long_length]
      decide
    · rw [long_length]
      exact apart_disjoint (.inr le_rfl)
    · intro i
      unfold longVector
      split
      · exact RSA.RAM.Lib.Compose.data_word (by change 1 ≤ 1; decide)
      · exact Nat.zero_le _
  obtain ⟨z, h⟩ := writeback_placed ready live here
  have stores : Spec.Stores z.mem (Spec.answer longVector) := h.stores
  change Delivery _ _ _ _ _ _ (Spec.answer longVector)
    (1 + OutStream.cost true (List.ofFn longVector)) at h
  have path := h.run_eq
  rw [long_length, long_cost] at path
  have header := h.header
  rw [long_length] at header
  have keep (a : ℕ) (ha : 516 ≤ a) : z.mem a = s.mem a :=
    h.unused h.member a (by rw [long_length]; exact ha)
  have tag (i : ℕ) (hi : i < 257) := h.tags ⟨i, long_length.symm ▸ hi⟩
  have first := tag 0 (by decide)
  have old := tag 203 (by decide)
  have ctrl := tag 255 (by decide)
  have sign := tag 256 (by decide)
  simp only [List.get_eq_getElem, long_reply, List.getElem_cons_zero,
    List.getElem_cons_succ] at first old ctrl sign
  rw [List.getElem_append_left (by rw [List.length_replicate]; decide),
    List.getElem_replicate] at old
  rw [List.getElem_append_right (by rw [List.length_replicate]; decide)] at ctrl sign
  simp only [List.length_replicate] at ctrl sign
  exact ⟨z, path, h.stopped, h.final_pc, stores, header.1, first.1, old.1, ctrl.1, sign.1,
    header.2, ctrl.2, sign.2, keep⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.empty_buffer
#print axioms CVPRelease.PublicCopy.last_is_control
#print axioms CVPRelease.PublicCopy.one_failure
#print axioms CVPRelease.PublicCopy.one_success
#print axioms CVPRelease.PublicCopy.long_success
