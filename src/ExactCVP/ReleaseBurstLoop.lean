import ExactCVP.ReleaseBurstRound

/-! Backward induction on the yet-to-be-loaded prefix. The remaining
footprint starts beyond each completed triple. The induction never needs
a word, or even an ID width, from the suppressed part of the row. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

theorem head_sub : writes q 1 ⊆ footprint q (n+1) := by
  rw [footprint, ite_eq_right (Nat.succ_ne_zero _)]
  exact Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (by omega))

theorem tail_sub : footprint (q+3) n ⊆ footprint q (n+1) := by
  rw [show footprint q (n+1) = writes q (n+1) by simp [footprint]]
  exact footprint_sub.trans (Finset.union_subset_union (Finset.Subset.refl _)
    (rg_subset (by omega) (by omega)))

theorem ctl_writes : ctl ∈ writes q n :=
  Finset.mem_union_left _ (Finset.mem_insert_self _ _)

theorem keep_head {hit : Chronology.Hit u} (high : 256 < q)
    (data : WordsAt a q (words hit))
    (tail : SameOutside (footprint (q+3) n) (a.update ctl 1) v) : WordsAt v q (words hit) := by
  have fr := ((SameOutside.refl _ a).update ctl_writes 1).trans (tail.mono footprint_sub)
  apply keep_words high _ data fr
  exact apart_disjoint (Or.inl (by rw [show (words hit).length = 3 from rfl]))

theorem keep_tail (lay : Layout w p m q (B+1)) (len : k+1+xs.length ≤ m)
    (data : WordsAt a (p+k+1) (Radix.encode xs))
    (fr : SameOutside (writes q 1) a v) : WordsAt v (p+(k+1)) (Radix.encode xs) := by
  rw [← Nat.add_assoc]
  apply wordsAt_frame data fr
  apply Disjoint.mono_right _ (lay.protect (by omega : 1 ≤ B+1))
  rw [Radix.encode, List.length_map]
  exact rg_subset (by omega) (by omega)

theorem cons_output {hit : Chronology.Hit u} {hs : List (Chronology.Hit u)}
    (head : WordsAt v q (words hit)) (tail : WordsAt v (q+3) (encode hs)) :
    WordsAt v q (encode (hit :: hs)) := by
  simp only [words, wordsAt_cons] at head
  simp only [encode, List.flatMap_cons, words, List.cons_append, List.nil_append, wordsAt_cons]
  exact ⟨head.1,head.2.1,head.2.2.1,tail⟩

/-- All counts here refer to actual visits, starting at the current cursor k. -/
structure Finished (p m : ℕ) (i : Fin u) (right : Bool) (B q k : ℕ) (xs : List (Fin u))
    (v : Memory) : Prop where
  finalState : Ready p m i right (B-xs.length) (q+3*xs.length) (k+xs.length) v
  out : WordsAt v q (encode (xs.map (make right i)))
  ctrl : v ctl = 1

theorem loop_checked (lay : Layout w p m q B) (hk : k ≤ m)
    (s : Ready p m i right B q k a) (len : xs.length = min B (m-k))
    (data : WordsAt a (p+k) (Radix.encode xs)) (wide : Fits w i xs) :
    Checked w loop a (remaining (p+k) q xs.length) (footprint q xs.length)
      (Finished p m i right B q k xs) := by
  induction xs generalizing B q k a with
  | nil =>
    have off : ¬0 < a (r[21] : Fin 256).val := by
      change ¬0 < a 21
      rw [s.test, gate]
      rw [List.length_nil] at len
      split <;> omega
    refine Checked.done (by simp [LocalReg]) off lay.room (s.wide lay.quota) ?_ ?_
    · exact startup_footprint (Finset.mem_insert_self _ _)
    · exact ⟨s.ctrl, wordsAt_nil _ _, by simp⟩
  | cons j xs ih =>
    rw [List.length_cons] at len
    have lt : k < m := by omega
    have rest : k+1+xs.length ≤ m := by omega
    cases B with
    | zero => omega
    | succ B =>
      have on : 0 < a (r[21] : Fin 256).val := by
        change 0 < a 21
        rw [s.test, gate, ite_eq_right lt.ne]
        omega
      have pair : a (p+k) = (j.val : ℤ) ∧ WordsAt a (p+k+1) (Radix.encode xs) :=
        wordsAt_cons.mp data
      obtain ⟨wi,wj⟩ := wide j List.mem_cons_self
      have step := round_checked lay lt s wi wj pair.1
      rw [List.length_cons, remaining]
      refine Checked.more (by simp [LocalReg]) on lay.room (s.wide lay.quota) ctl_writes step head_sub ?_
      rintro b fr ⟨next,here⟩
      have suffix := keep_tail lay rest pair.2 fr
      have tail := ih lay.next lt next.ctrl (by omega) suffix
        (fun x hx => wide x (List.mem_cons_of_mem _ hx))
      rw [← Nat.add_assoc p k 1] at tail
      refine tail.mono tail_sub ?_
      intro c fc result
      refine ⟨?_, cons_output (keep_head lay.dst here fc) result.out, result.ctrl⟩
      rw [List.length_cons, show B+1-(xs.length+1) = B-xs.length by omega,
        show q+3*(xs.length+1) = q+3+3*xs.length by omega,
        show k+(xs.length+1) = k+1+xs.length by omega]
      exact result.finalState

end CVPRelease.Burst

