import ExactCVP.ReleaseWinnerRAMEmit

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

open Winners (Cell revise scan)
variable {c : Option (Cell u)}

/-! # Output order and the contiguous prefix of emitted IDs -/

/-- Apply the supplied specification's pick to a prefix, using the completed fold. -/
def emitted (key : Fin u → ℕ) (score : Fin u → ℤ) (j : ℕ) :=
  ((upto u j).filterMap (Winners.pick key (scan key score (List.finRange u)))).map Prod.snd

theorem emitted_zero (key : Fin u → ℕ) (score : Fin u → ℤ) : emitted key score 0 = [] := by
  simp [emitted, upto_zero]

theorem emitted_full (key : Fin u → ℕ) (score : Fin u → ℤ) :
    emitted key score u = Winners.ids key score := by
  rw [emitted, upto_full]
  rfl

theorem emitted_le (key : Fin u → ℕ) (score : Fin u → ℤ) (j : ℕ) :
    (emitted key score j).length ≤ j := by
  rw [emitted, List.length_map]
  have le {α β : Type} (f : α → Option β) (xs : List α) : (xs.filterMap f).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => cases h : f x <;> simp [h] <;> omega
  apply (le _ _).trans
  simp [upto]

theorem ids_le (key : Fin u → ℕ) (score : Fin u → ℤ) : (Winners.ids key score).length ≤ u :=
  emitted_full key score ▸ emitted_le key score u

theorem emitted_bound (key : Fin u → ℕ) (score : Fin u → ℤ) (j : ℕ) :
    (emitted key score j).length ≤ (Winners.ids key score).length := by
  let pick := Winners.pick key (scan key score (List.finRange u))
  change ((upto u j).filterMap pick |>.map Prod.snd).length ≤
    ((List.finRange u).filterMap pick |>.map Prod.snd).length
  have eq : (List.finRange u).filterMap pick = (upto u j).filterMap pick ++
      ((List.finRange u).drop j).filterMap pick := by
    rw [← List.filterMap_append, upto, List.take_append_drop]
  rw [eq, List.length_map, List.length_map, List.length_append]
  omega

theorem emitted_step {d : Cell u} (hd : scan key score (List.finRange u) (key i) = some d) :
    emitted key score (i.val+1) =
      if i = d.last then emitted key score i.val ++ [d.winner] else emitted key score i.val := by
  unfold emitted
  rw [upto_step, List.filterMap_append, List.map_append]
  by_cases eq : i = d.last
  · rw [ite_eq_left eq]
    simp [Winners.pick, hd, ite_eq_left eq]
  · rw [ite_eq_right eq]
    simp [Winners.pick, hd, eq]

structure Stream (B : Bases) (xs : List (Fin u)) (m : Mem) : Prop where
  ids : Radix.IDs m B.out xs
  count : m 220 = (xs.length : ℤ)

variable {xs : List (Fin u)}

theorem Stream.words (h : Stream B xs m) :
    WordsAt m B.out (xs.map fun i => (i.val : ℤ)) := Radix.ids_iff.mp h.ids

theorem Stream.keep (lay : Layout W B u K) (h : Stream B xs m)
    (fr : SameOutside regs m v) : Stream B xs v := by
  have := lay.out.high
  exact ⟨fun j hj => (fr _ (by rw [mem_regs]; omega)).trans (h.ids j hj),
    (fr _ (by simp [mem_regs])).trans h.count⟩

theorem Stream.snoc (lay : Layout W B u K) (h : Stream B xs m)
    (fr : SameOutside (emitWrites B xs.length) m v)
    (last : v (B.out+xs.length) = (i.val : ℤ)) (count : v 220 = ((xs.length+1 : ℕ) : ℤ)) :
    Stream B (xs ++ [i]) v := by
  have := lay.out.high
  refine ⟨?_, by simpa using count⟩
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]
    apply Eq.trans _ (h.ids j lt)
    apply fr
    simp only [emitWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have eq : j = xs.length := by simp at hj; omega
    subst j
    simpa using last

theorem emit_sub (B : Bases) (lt : k < n) : emitWrites B k ⊆ output B n := by
  simp [emitWrites, Finset.insert_subset_iff, mem_output, mem_aux, lt]

/-- The loop's write set stops at the final length, also when the test is false
and the current count may already equal that length. -/
theorem conditional_emit (lay : Layout W B u K) (hk : k < K)
    (win : m 214 = (B.winner : ℤ)) (dest : m 216 = (B.out : ℤ)) (word : m 24 = (k : ℤ))
    (one : m 23 = 1) (data : Stream B xs m) (i : Fin u) (d : Cell u)
    (id : m (B.winner+k) = (d.winner.val : ℤ)) (le : i.val ≤ d.last.val)
    (flag : m 27 = guardWord i d.last) (len : n ≤ u)
    (space : (if i = d.last then xs ++ [d.winner] else xs).length ≤ n) :
    Costed W (.whilePos r[27] (block emitOps)) m 12 (output B n)
      (Stream B (if i = d.last then xs ++ [d.winner] else xs)) := by
  have width : bitCount (m 27) ≤ (W.env 0).width := by
    rw [flag]
    exact guard_bits lay.keys.count i d.last
  apply once (r := r[27]) (t := 6) lay.out.room (by simp [output, aux]) width
  · intro v hv
    exact hv.keep lay ((SameOutside.refl regs v).update (by simp [regs, aux]) 1)
  · change ¬0 < m 27 → _
    rw [flag, guard_pos le]
    intro off
    rw [ite_eq_right off]
    exact data
  · change 0 < m 27 → _
    rw [flag, guard_pos le]
    intro on
    rw [ite_eq_left on] at space ⊢
    have lt : xs.length < n := by simpa using space
    apply (emit_run lay hk (lt.trans_le len) win dest word id one data.count).mono
      (emit_sub B lt) le_rfl
    rintro v fr ⟨last, count, zero⟩
    exact ⟨data.snoc lay fr last count, zero⟩

#print axioms emitted_step
#print axioms conditional_emit

end CVPRelease.WinnerRAM
