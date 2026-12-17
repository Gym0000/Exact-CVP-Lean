import ExactCVP.ReleaseReverseRAMPacked
import ExactCVP.ReleaseReverseRAMExample

/-! # The two real calls of the mixed test on arbitrary dirty memory -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open ScalarBounds (attempts)
open IntegerReverse (trials timeoutAt)

private theorem count_of_run {q c : ℚ} {n b p : ℕ} {z : ℤ} {t : Scalar.Tape b}
    (h : IntegerReverse.run p q c t = (n,z)) : trials p q c t = n :=
  congrArg Prod.fst h

private theorem first_count :
    trials 1 1 (-5/2) (fun j : Fin (tapeBound 1 1) => decide (0 < j.val)) = 1 :=
  count_of_run IntegerReverse.first_accept.2.2

private theorem last_count {a : Bases} {m : Memory} (h : Result mixed a 3 1 m) : m 246 = 1 := by
  have hit := (h.last 0 rfl).attempts
  have out : program 1 1 mixed.q mixed.c mixed.tape = ![-3,3] := mixed_out
  rw [out, mixed_centers.2, mixed_chunks.1, mixed_q, first_count] at hit
  exact hit

private theorem output_words {a : Bases} {m : Memory} (h : Result mixed a 3 1 m) :
    WordsAt m a.vec [-3,3,1] := by
  have out := h.words
  have arr : vw mixed.answer = [-3,3,1] := by
    rw [Problem.answer, mixed_out]
    decide
  rw [arr] at out
  exact out

/-- Before the first instruction both destination words, all scalar
scratch and the compiler control cell may be arbitrarily large. -/
theorem mixed_dirty (dirty : Memory) :
    let a := packed 3 2
    let W := window a 3 2 1 1 3 1
    ∃ m, Input mixed a m ∧ (∀ j, j < 248 → m j = dirty j) ∧ m 256 = dirty 256 ∧
      (∀ i : Fin 2, m (a.vec+i.val) = dirty (a.vec+i.val)) ∧
      Runs W text m (ticks 3 2 3 1 1) (writes a.vec 2) (fun u =>
        WordsAt u a.vec [-3,3,1] ∧ u 244 = -3 ∧ u 246 = 1 ∧
        u 249 = (a.rows+16 : ℕ) ∧ u 251 = 0 ∧ u (a.vec+2) = m (a.vec+2)) := by
  intro a W
  obtain ⟨m, h, low, ctrl, _, old, _⟩ := packed_input mixed dirty
  refine ⟨m, h, low, ctrl, old, ?_⟩
  have sep := packed_separate mixed.hk 1 1
  apply (runs (tight sep 3 1) mixed_bounds h).result
  intro u fr r
  have value := (r.last 0 rfl).value
  have out : program 1 1 mixed.q mixed.c mixed.tape = ![-3,3] := mixed_out
  rw [out] at value
  exact ⟨output_words r, value, last_count r, r.pointers.rowPtr, r.pointers.count,
    kept fr (by change 256 < (packed 3 2).vec+2; decide) (by rw [mem_rg]; exact fun hj => (Nat.lt_irrefl _ hj.2))⟩

/-- The two scalar returns are strictly ordered prefixes of the placed
execution. The second counter is one while the first reaches the cap. -/
theorem mixed_placed {s : State} {P : Program} {a : Bases}
    (b : Separate a 3 2 1 1) (h : Input mixed a s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ z fuel j l v u, Execution (window a 3 2 1 1 3 1) P.length P s z mixed a 3 1 fuel ∧
      j < l ∧ l ≤ fuel ∧ run P j s = PMF.pure v ∧ run P l s = PMF.pure u ∧
      v.mem 242 = 0 ∧ v.mem 244 = 3 ∧ v.mem 246 = (attempts 1 : ℤ) ∧
      u.mem 242 = 1 ∧ u.mem 244 = -3 ∧ u.mem 246 = 1 ∧
      WordsAt z.mem a.vec [-3,3,1] := by
  obtain ⟨z, fuel, e⟩ := execution (tight b 3 1) mixed_bounds h live code
  obtain ⟨j, l, visits, order⟩ := e.schedule (tight b 3 1) mixed_bounds h live code
  obtain ⟨_, v, _, first, _, c₁⟩ := (visits 1 (by decide)).1.finish
  obtain ⟨_, u, _, snd, _, c₀⟩ := (visits 0 (by decide)).1.finish
  have earlier := order 0 1 (by decide) (by decide)
  have right := c₁.exhausted mixed_status.1
  obtain ⟨_, _, _, flag, _⟩ := c₀.accepted mixed_status.2
  have out : program 1 1 mixed.q mixed.c mixed.tape = ![-3,3] := mixed_out
  have v₁ := c₁.sample.value
  have v₀ := c₀.sample.value
  have cnt := c₀.sample.attempts
  rw [out] at v₁ v₀ cnt
  rw [mixed_centers.2, mixed_chunks.1, mixed_q, first_count] at cnt
  exact ⟨z, fuel, _, _, v, u, e, earlier.trans_le (Nat.le_add_right _ _),
    (visits 0 (by decide)).2, first, snd, right.2.1, v₁, right.2.2.1, flag, v₀, cnt,
    output_words e.result⟩

#print axioms mixed_dirty
#print axioms mixed_placed

end CVPRelease.ReverseRAM
