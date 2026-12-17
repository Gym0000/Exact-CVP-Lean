import ExactCVP.ReleaseScalarLoopResident

/-!
# An exact physical scalar round

The reader consumes a full slot before testing validity. The counter
and the fallback survive both calls, including the Gaussian subroutine.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open ExpLoop (Exact)

variable {W : Window} {m n : Memory} {q c : ℚ} {w p src d l : ℕ}
  {x : Scalar.Tape (tapeSize q c p)} {a : Option ℤ}

/-- The final pair and attempt status remain visible at return. -/
def Last (x : Scalar.Tape (tapeSize q c p)) (d : ℕ) (a : Option ℤ) (m : Memory) : Prop :=
  ∃ i : Fin (attempts p), d = i.val + 1 ∧ slot x i = a ∧
    Words m (pair x i).1.val (pair x i).2.val ∧ Answer m a

theorem Last.control (last : Last x d a m) : Last x d a (m.update ctl 1) := by
  obtain ⟨i, hd, item, args, ans⟩ := last
  have fr := (SameOutside.refl Attempt.writes m).update Attempt.control_mem 1
  refine ⟨i, hd, item, Attempt.words_frame args fr, ?_⟩
  cases a <;> simpa [Answer, Finsupp.update_apply, show ctl = 256 from rfl] using ans

/-- Destination 243 is preserved across counter updates and selection. -/
theorem last_of_round (i : Fin (attempts p))
    (args : Words m (pair x i).1.val (pair x i).2.val) (ans : Answer m (slot x i))
    (fr : SameOutside auxWrites m n) (reg : Registers c (i.val+1) l (slot x i) n) :
    Last x (i.val+1) (slot x i) n := by
  refine ⟨i, rfl, rfl, ⟨(fr 240 (by decide)).trans args.index,
    (fr 241 (by decide)).trans args.coin⟩, ?_⟩
  have flag := reg.status
  cases e : slot x i with
  | none =>
    rw [e] at flag
    exact flag
  | some k =>
    rw [e] at ans flag
    change m 242 = 1 ∧ m 243 = k at ans
    exact ⟨flag, (fr 243 (by decide)).trans ans.2⟩

/-- Strengthening the consecutive reader contract to its exact clock. -/
theorem read_exact (b : Bounds W q c w p src) (i : Fin (attempts p))
    (r : Roll.Resident m q c p src (n := attempts p) x i.val) :
    Exact W Roll.rollText m (Roll.ticks (blockSize q c p)) Roll.writes (fun v =>
      Roll.Resident v q c p src (n := attempts p) x (i.val+1) ∧
      Words v (pair x i).1.val (pair x i).2.val) := by
  obtain ⟨v, path, out, fr, wr⟩ := Roll.roll_exact (b.tape.atBlock i)
    r.header r.cursor (Roll.tagged_chunk r.data i)
  exact ⟨v, path, ⟨r.next i b.high fr out, out.words⟩, fr, wr⟩

/-- A genuine call on the two just-read words. Both numerical range
proofs come from decoding the tape, independently of its bits. -/
theorem proposal_exact (b : Bounds W q c w p src) (i : Fin (attempts p))
    (r : Roll.Resident m q c p src (n := attempts p) x i.val) :
    Exact W (.seq Roll.rollText Attempt.text) m
      (Roll.ticks (blockSize q c p) + Attempt.steps q c p (pair x i).1.val (pair x i).2.val)
      (Roll.writes ∪ Attempt.writes) (fun v =>
        Roll.Resident v q c p src (n := attempts p) x (i.val+1) ∧
        Words v (pair x i).1.val (pair x i).2.val ∧ Answer v (slot x i)) := by
  apply (read_exact b i r).seq Finset.subset_union_left Finset.subset_union_right
  rintro u _ ⟨next, args⟩
  obtain ⟨v, path, result, fr, wr⟩ := Attempt.exact_of_width b.room b.fit next.header args
    b.positive b.precision b.qbits b.cbits (pair x i).1.isLt (pair x i).2.isLt
  exact ⟨v, path, ⟨resident_frame b.high next (fr.mono Finset.subset_union_left),
    result.words, result.answer⟩, fr, wr⟩

/-- One iteration through the final branch, before the loop back edge. -/
theorem body_exact (b : Bounds W q c w p src) (i : Fin (attempts p))
    (total : i.val + (l+1) = attempts p) (r : Position src x i.val (l+1) none m) :
    Exact W body m (bodySteps x i) loopWrites (fun v =>
      Position src x (i.val+1) l (slot x i) v ∧ Last x (i.val+1) (slot x i) v) := by
  apply (proposal_exact b i r.resident).seq Finset.subset_union_left aux_subset
  rintro u fr ⟨next, args, ans⟩
  have reg := r.pending fr
  have gd : bits (u 245) ≤ (W.env 0).width := by
    rw [reg.guard]
    exact b.counter (by omega)
  have ct : bits (u 246) ≤ (W.env 0).width := by
    rw [reg.counter]
    exact b.counter i.isLt.le
  obtain ⟨v, path, saved, frame, wr⟩ :=
    finish_exact b.room reg ans gd ct (fun _ => b.value i)
  exact ⟨v, path, ⟨⟨resident_frame b.high next (frame.mono Finset.subset_union_right),
    saved⟩, last_of_round i args ans frame saved⟩, frame, wr⟩

end CVPRelease.ScalarLoop
