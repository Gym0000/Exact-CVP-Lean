import ExactCVP.ReleaseRollCode

/-!
# Register transfers around the two readers

Each safety proof bounds only the operands used by the corresponding
straight-line code. The end cursor is copied as an address-sized number,
including when it is exactly the exclusive end of the window.
-/

namespace CVPRelease.Roll
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {src s t : ℕ} {m : Memory}
  {x : Scalar.Tape s} {y : Scalar.Tape t}

theorem prepare_safe (b : Bounds w src s t)
    (base : m 225 = (src : ℤ)) (len : m 233 = (s : ℤ)) : safeBlock w prepare m := by
  have room := b.first.room
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have hend := b.first.end_le
  have ptr : bits (src : ℤ) ≤ (w.env 0).width := address_word (by omega)
  have width : bits (s : ℤ) ≤ (w.env 0).width := address_word (by omega)
  simp at ptr width
  simp [prepare, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, base, len]
  omega

theorem prepare_input (b : Bounds w src s t)
    (base : m 225 = (src : ℤ)) (len : m 233 = (s : ℤ))
    (data : Pilot.B.Tagged m src (List.ofFn x)) :
    Draw.InputAt (evalBlock prepare m) src (List.ofFn x) := by
  refine Draw.InputAt.ofFn ?_ ?_ (tags_of_frame (evalBlock_frame (prepare_writes m)) b.high data)
  all_goals simp [prepare, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, base, len]

theorem advance_safe (b : Bounds w src s t)
    (out : Draw.OutputAt m src (List.ofFn x)) (len : m 234 = (t : ℤ)) :
    safeBlock w advance m := by
  have room := b.first.room
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have hend := b.end_le
  have ptr : bits (m 21) ≤ (w.env 0).width := by
    rw [out.cursor, List.length_ofFn]
    exact address_word b.first.end_le
  have width : bits (t : ℤ) ≤ (w.env 0).width := address_word (by omega)
  have acc : bits (m 20) ≤ (w.env 0).width :=
    out.width.trans (by rw [List.length_ofFn]; exact b.first.wide)
  simp at width
  simp [advance, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, out.empty, len, ptr, acc]
  omega

theorem advance_input (b : Bounds w src s t)
    (out : Draw.OutputAt m src (List.ofFn x)) (len : m 234 = (t : ℤ))
    (data : Pilot.B.Tagged m (src + s) (List.ofFn y)) :
    (evalBlock advance m) 240 = (Pilot.B.pack (List.ofFn x) : ℤ) ∧
      Draw.InputAt (evalBlock advance m) (src + s) (List.ofFn y) := by
  have high := b.high
  refine ⟨?_, Draw.InputAt.ofFn ?_ ?_
    (tags_of_frame (evalBlock_frame (advance_writes m)) (by omega) data)⟩
  all_goals simp [advance, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    out.empty, out.value, out.cursor, len]

theorem finish_safe (b : Bounds w src s t)
    (out : Draw.OutputAt m (src + s) (List.ofFn y)) : safeBlock w finish m := by
  have room := b.first.room
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have ptr : bits (m 21) ≤ (w.env 0).width := by
    rw [out.cursor, List.length_ofFn]
    exact address_word b.second.end_le
  have acc : bits (m 20) ≤ (w.env 0).width :=
    out.width.trans (by rw [List.length_ofFn]; exact b.second.wide)
  simp [finish, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, out.empty, ptr, acc]
  omega

theorem finish_output {i : ℕ} (index : m 240 = (i : ℤ))
    (out : Draw.OutputAt m (src + s) (List.ofFn y)) :
    SamplingABI.Words (evalBlock finish m) i (Pilot.B.pack (List.ofFn y)) ∧
      (evalBlock finish m) 225 = ((src + (s + t) : ℕ) : ℤ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals simp [finish, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    out.empty, out.value, out.cursor, index, add_assoc]

end CVPRelease.Roll
