import ExactCVP.ReleaseWalkFinishCode

/-!
# Exact execution from the resident cursor

A valid saved word fits even when the replies have no connection to the
underlying block. No scratch contents occur in the input bounds. The
sanitizer requires only a zero tag in the negative case.
-/

namespace CVPRelease.WalkFinish

open WalkState CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {N P base dst h r : ℕ} {x : Block N} {m : Memory} {s : State}
  {out : Option (Coord N)} {W : Window}

/-- Both the encoded option and the untagged candidate fit the same
height bound, including a spurious positive on the last child. -/
theorem candidate_bits (valid : s.Valid h) :
    (bestWord s.best).size ≤ h+3 ∧ ∀ v, s.candidate = some v → v.size ≤ h+3 := by
  obtain ⟨_, goal, best, cand⟩ := valid.sums
  exact ⟨(Nat.size_le_size best).trans goal, fun v eq =>
    (Nat.size_le_size ((cand v eq).trans (Nat.le_succ _))).trans goal⟩

theorem prepare_safe (a : s.At h P m) (valid : s.Valid h) (base : ℕ) :
    safeBlock (window h base P) prepareOps m := by
  have top := (room (N := P) le_rfl h base).ctrl
  have phase : bits (m 255) ≤ ((window h base P).env 0).width := by
    rw [a.phase]
    cases s.phase with
    | ask => exact Nat.zero_le _
    | abort => exact Writer.word_one _
    | finish => exact Writer.word_two _
  have best : bits (m 249) ≤ ((window h base P).env 0).width := by
    rw [a.best]
    exact data_word (candidate_bits valid).1
  simp [prepareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, Writer.word_one, phase, best]
  omega

theorem prepare_path (a : s.At h P m) (valid : s.Valid h) (base : ℕ) :
    Edge.ExactRun (window h base P) (block prepareOps) m (evalBlock prepareOps m) 3 writes := by
  apply Edge.ExactRun.ofBlock prepareOps (prepare_safe a valid base)
  simp [prepareOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]

/-- Word 245 is a signed difference. In particular it is -1 on abort
and 0 for a present candidate of value zero. -/
theorem prepared_words (a : s.At h P m) :
    let u := evalBlock prepareOps m
    u 20 = 1 ∧ u 246 = (s.phase.code : ℤ) - 1 ∧ u 245 = (bestWord s.best : ℤ) - 1 := by
  simp [prepareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, a.phase, a.best]

theorem supply (a : s.At h P m) (valid : s.Valid h) (stop : s.phase ≠ .ask) :
    VerifyBlock.Supply (evalBlock prepareOps m) s.candidate ∧
    (s.phase = .abort → (evalBlock prepareOps m) 245 = -1) := by
  obtain ⟨_, flag, value⟩ := prepared_words a
  cases e : s.phase with
  | ask => contradiction
  | abort =>
    rw [e] at flag
    rw [valid.abort e] at value
    rw [State.candidate, e]
    exact ⟨flag, fun _ => value⟩
  | finish =>
    obtain ⟨v, saved⟩ := Option.ne_none_iff_exists'.mp (valid.finish e).2
    rw [e] at flag
    simp only [saved, bestWord, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at value
    rw [State.candidate, e, ite_eq_left rfl, saved]
    exact ⟨⟨flag, value⟩, by intro eq; contradiction⟩

theorem ready (hN : 0 < N) (fit : N ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x)
    (a : s.At h P m) (valid : s.Valid h) (stop : s.phase ≠ .ask) :
    VerifyBlock.Ready (window h base P) hN base x s.candidate (evalBlock prepareOps m) := by
  have frame := (prepare_path a valid base).frame
  have params := keep_fixed fixed frame
  have input : VerifyBlock.Input (evalBlock prepareOps m) base x s.candidate :=
    ⟨params.dim, params.source, keep_encoded high enc frame, (supply a valid stop).1⟩
  refine input.ready hN high (room fit h base) ?_ (candidate_bits valid).2
  intro i j
  obtain ⟨a₁,a₂,a₃⟩ := hx i j
  have scale := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right h 3)
  exact ⟨a₁.trans_le scale, a₂.trans_le scale, a₃.trans_le scale⟩

theorem zero_safe (top : 256 < W.hi) (m : Memory) : safeBlock W zeroOps m := by
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  simp [zeroOps, safeBlock, safeOp, Named.Op.lower, Op.instruction,
    operands, memoryAddresses, zero]
  omega

/-- The positive jump skips all stores. On a zero tag the three constant
stores and the compiler transfer are safe in completely arbitrary memory. -/
theorem sanitize_path (top : 256 < W.hi) (result : BlockABI.Result m out) :
    ∃ u, Edge.ExactRun W sanitize m u (sanitizeTicks out) writes ∧
      (ResultWords.encode out).At u := by
  cases out with
  | none =>
    change m 250 = 0 at result
    have off : ¬0 < m 250 := by omega
    have wide : bits (m 250) ≤ (W.env 0).width := by rw [result]; exact Nat.zero_le _
    have dest : writesIn writes zeroOps m := by
      simp [zeroOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
    have path := (Writer.block_trace zeroOps (zero_safe top m) dest).ifNonpos
      (r := r[250]) (a := .skip) off top wide (by change 256 ∈ writes; rw [mem_writes]; omega)
    refine ⟨_, ⟨path.steps, path.frame, path.writes⟩, ?_⟩
    constructor <;> simp [zeroOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      show ctl = 256 by rfl, result, ResultWords.encode, ResultWords.empty, Verdict.word]
  | some p =>
    obtain ⟨flag,i,j,k⟩ := result
    have on : 0 < m 250 := by omega
    have wide : bits (m 250) ≤ (W.env 0).width := by rw [flag]; exact Writer.word_one _
    have path := (Build.Trace.skip W writes m).ifPos (r := r[250]) (b := block zeroOps) on top wide
    exact ⟨m, ⟨path.steps, path.frame, path.writes⟩, flag, i, j, k⟩

/-- Exact length, physical write prefix and all four words from the
original memory reader, in one execution witness. -/
theorem exact_run (hN : 0 < N) (fit : N ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x)
    (a : s.At h P m) (valid : s.Valid h) (stop : s.phase ≠ .ask) :
    ∃ u, Edge.ExactRun (window h base P) text m u
        (ticks s.candidate (verify hN x s.candidate)) writes ∧ (selected m).At u := by
  have start := prepare_path a valid base
  have input := ready hN fit high hx fixed enc a valid stop
  obtain ⟨v, mid, result⟩ := VerifyBlock.exact_run input
  obtain ⟨u, last, words⟩ := sanitize_path input.1 result
  rw [selected_eq hN a fixed enc]
  exact ⟨u, start.seq ((mid.enlarge verifier_subset).seq last), words⟩

theorem runs (hN : 0 < N) (fit : N ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed m N P base dst h r) (enc : BlockABI.Encoded m base x)
    (a : s.At h P m) (valid : s.Valid h) (stop : s.phase ≠ .ask) :
    Runs (window h base P) text m (ticks s.candidate (verify hN x s.candidate)) writes
      (fun u => (selected m).At u ∧ Fixed u N P base dst h r ∧ BlockABI.Encoded u base x ∧
        BlockABI.Result u (verify hN x s.candidate) ∧
        BlockABI.observe N u = verify hN x s.candidate) := by
  obtain ⟨u, path, words⟩ := exact_run hN fit high hx fixed enc a valid stop
  have out := words
  rw [selected_eq hN a fixed enc] at out
  have result := ResultWords.result out
  exact path.runs ⟨words, keep_fixed fixed path.frame, keep_encoded high enc path.frame,
    result, BlockABI.observe_result _ result⟩

#print axioms candidate_bits
#print axioms prepare_safe
#print axioms prepare_path
#print axioms prepared_words
#print axioms supply
#print axioms ready
#print axioms zero_safe
#print axioms sanitize_path
#print axioms exact_run
#print axioms runs

end CVPRelease.WalkFinish
