import ExactCVP.ReleaseParseDynamicText

/-! # The three data paths of a single iteration -/

namespace CVPRelease.Parse.Dynamic

open LinftySVP.Algorithm (Memory bits addressBits bits_add_bound)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose

variable {m : Memory} {d a L F i k N : ℕ} {zs : List ℤ} {z : ℤ} {b : Bool}

private theorem unary_run (layout : Layout d a L F)
    (h : Holds d ⟨.unary k, zs⟩ m) (tag : m 2 = digit b) (fit : k ≤ L) :
    Runs (window F L) (block unaryOps) m 3 (arms d N)
      (Holds d (push ⟨.unary k, zs⟩ b)) := by
  let w := window F L
  have room : 256 < w.hi := layout.room
  have bound : k ≤ w.hi := fit.trans ((Nat.le_add_left ..).trans layout.input)
  have word : addressBits k ≤ (w.env 0).width := address_word bound
  have zero : bits 0 = 0 := rfl
  have one : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have acc : m 5 = 0 := h.acc
  have cnt : m 4 = ↑k := h.left
  have writes : writesIn (Finset.Ico 2 12) unaryOps m := by
    simp [unaryOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  have ok : safeBlock w unaryOps m := by
    cases b <;>
      simp [unaryOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
        LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, tag, digit, cnt, acc] <;>
      (repeat' apply And.intro) <;> omega
  refine (block_proof ok writes).runs.mono (by intro x hx; simp at hx ⊢; omega)
    le_rfl ?_
  rintro v fr rfl
  have lo := layout.dst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => (fr _ (by simp; omega)).trans (h.table j)⟩
  all_goals
    cases b <;>
      simp [unaryOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
        LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.unit, h.dst, h.count,
        cnt, acc, tag, push, Phase.header, Phase.count, Phase.clean, Phase.acc, digit]

private theorem digit_run (layout : Layout d a L F)
    (h : Holds d ⟨.body (k+1) z, zs⟩ m) (tag : m 2 = digit b)
    (fit : k + 1 ≤ L) (mag : bits z ≤ L) :
    Runs (window F L) (block digitOps) m 3 (arms d N)
      (Holds d (push ⟨.body (k+1) z, zs⟩ b)) := by
  let w := window F L
  have room : 256 < w.hi := layout.room
  have bound : k + 1 ≤ w.hi := fit.trans ((Nat.le_add_left ..).trans layout.input)
  have word : bits ((k : ℤ) + 1) ≤ (w.env 0).width := by simpa using address_word bound
  have wide : L + 2 ≤ (w.env 0).width := by simp [Window.env, w, window]
  have big := bits_add_bound _ _ mag mag
  have zero : bits 0 = 0 := rfl
  have one : bits 1 = 1 := rfl
  have acc : m 5 = z := h.acc
  have cnt : m 4 = ↑(k + 1) := h.left
  have writes : writesIn (Finset.Ico 2 12) digitOps m := by
    simp [digitOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  have ok : safeBlock w digitOps m := by
    cases b <;>
      simp [digitOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
        LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, tag, digit, h.unit, cnt, acc] <;>
      (repeat' apply And.intro) <;> omega
  refine (block_proof ok writes).runs.mono (by intro x hx; simp at hx ⊢; omega)
    le_rfl ?_
  rintro v fr rfl
  have lo := layout.dst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => (fr _ (by simp; omega)).trans (h.table j)⟩
  all_goals
    simp [digitOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.unit, h.dst, h.count,
      cnt, acc, tag, h.mode, h.flag, push, Phase.header, Phase.count, Phase.clean,
      Phase.acc, shift, two_mul]

private theorem snoc {m u : Memory} {d : ℕ} {zs : List ℤ} {x : ℤ} (old : WordsAt m d zs)
    (kept : ∀ j < zs.length, u (d + j) = m (d + j)) (last : u (d + zs.length) = x) :
    WordsAt u d (zs ++ [x]) := by
  intro j
  rw [List.get_eq_getElem]
  by_cases lt : j.val < zs.length
  · rw [List.getElem_append_left lt, kept j.val lt]
    exact wordsAt_get old _ lt
  · have eq : j.val = zs.length := by have := j.isLt; simp at this; omega
    rw [List.getElem_append_right (by omega)]
    simpa [eq] using last

private theorem sign_safe (layout : Layout d a L F)
    (h : Holds d ⟨.body 0 z, zs⟩ m) (tag : m 2 = digit b)
    (fit : zs.length < L) (mag : bits z ≤ L) :
    safeBlock (window F L) signOps m := by
  let w := window F L
  let p := d + zs.length
  have room : 256 < w.hi := layout.room
  have hi : p < w.hi := (Nat.add_lt_add_left fit d).trans_le layout.output
  have lo : 257 ≤ p := layout.dst.trans (Nat.le_add_right ..)
  have cnt : m 11 = ↑zs.length := h.count
  have dst : m 7 = ↑p := h.dst
  have acc : m 5 = z := h.acc
  have ptr : addressBits p ≤ (w.env 0).width := address_word hi.le
  have num : addressBits zs.length ≤ (w.env 0).width :=
    address_word (w := w) ((Nat.le_add_left zs.length d).trans hi.le)
  have wide : L + 2 ≤ (w.env 0).width := by simp [Window.env, w, window]
  have zero : bits 0 = 0 := rfl
  have one : bits 1 = 1 := rfl
  have two : bits 2 = 2 := rfl
  have neg : bits (-1) = 1 := rfl
  have nz : bits (-z) = bits z := by simp [bits, FasterSVP.RAM.bits]
  change safeBlock w signOps m
  cases b <;>
    simp [signOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, tag, digit, h.unit, cnt, acc, dst,
      show 7 ≠ p by omega, show 8 ≠ p by omega, show 11 ≠ p by omega] <;>
    (repeat' apply And.intro) <;> omega

private theorem sign_writes (h : Holds d ⟨.body 0 z, zs⟩ m) :
    writesIn (insert (d + zs.length) (Finset.Ico 2 12)) signOps m := by
  let p := d + zs.length
  have dst : m 7 = ↑p := h.dst
  change writesIn (insert p (Finset.Ico 2 12)) signOps m
  simp [signOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.writeAddress, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, dst]

private theorem sign_run (layout : Layout d a L F)
    (h : Holds d ⟨.body 0 z, zs⟩ m) (tag : m 2 = digit b)
    (fit : zs.length < N) (size : N ≤ L) (mag : bits z ≤ L) :
    Runs (window F L) (block signOps) m 9 (arms d N)
      (Holds d (push ⟨.body 0 z, zs⟩ b)) := by
  have cert := block_proof (sign_safe layout h tag (fit.trans_le size) mag) (sign_writes h)
  refine cert.runs.mono (by intro x hx; simp at hx ⊢; omega) le_rfl ?_
  rintro v fr rfl
  let p := d + zs.length
  have lo := layout.dst
  have high : 257 ≤ p := lo.trans (Nat.le_add_right ..)
  have dst : m 7 = ↑p := h.dst
  have cnt : m 11 = ↑zs.length := h.count
  have acc : m 5 = z := h.acc
  have left : m 4 = 0 := h.left
  have endEq : d + (zs ++ [signed z b]).length = p + 1 := by simp [p, Nat.add_assoc]
  have stored : evalBlock signOps m p = signed z b := by
    cases b <;>
      simp [signOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
        LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.unit, dst, tag, acc,
        signed, digit, show p ≠ 7 by omega, show p ≠ 11 by omega, show p ≠ 3 by omega,
        show p ≠ 9 by omega, show p ≠ 5 by omega]
  change Holds d ⟨.unary 0, zs ++ [signed z b]⟩ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, snoc h.table ?_ stored⟩
  case refine_8 =>
    intro j hj
    exact fr _ (by simp; omega)
  all_goals
    try simp only [Phase.header, Phase.count, Phase.clean, Phase.acc, endEq]
    simp [signOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.unit, dst, left, cnt,
      show 7 ≠ p by omega, show 8 ≠ p by omega, show 11 ≠ p by omega, show 4 ≠ p by omega]

/-- A round may append at most one word. The postcondition includes every
old word, so repetition and zero erasure are both allowed. -/
theorem dispatch_run {q : Scan} (layout : Layout d a L F)
    (h : Holds d q m) (tag : m 2 = digit b) (small : Small i q) (time : i < L)
    (fit : (push q b).out.length ≤ N) (size : N ≤ L) :
    Runs (window F L) dispatch m 15 (arms d N) (Holds d (push q b)) := by
  let w := window F L
  have room : 256 < w.hi := layout.room
  have one : bits 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have stable : ∀ v, Holds d (push q b) v → Holds d (push q b) (v.update ctl 1) :=
    fun _ hv => hv.control layout.dst
  have count := small.count.trans time.le
  have mag := small.acc.trans time.le
  obtain ⟨phase, zs⟩ := q
  cases phase with
  | unary k =>
    have mode : m 3 = 1 := h.mode
    apply positive (k := 3) (by change 0 < m 3; omega) layout.room
      (by change bits (m 3) ≤ _; rw [mode]; exact one) (by decide)
    exact unary_run layout h tag count
  | body k z =>
    have mode : m 3 = 0 := h.mode
    apply nonpositive (k := 12) (by change ¬ 0 < m 3; omega) layout.room (arms_ctrl ..)
      (by change bits (m 3) ≤ _; rw [mode]; exact zero) (by decide) stable
    have cnt : m 4 = ↑k := h.left
    have word : bits (m 4) ≤ (w.env 0).width := by
      rw [cnt]
      exact address_word ((show k ≤ L from count).trans ((Nat.le_add_left ..).trans layout.input))
    cases k with
    | succ k =>
      apply positive (k := 3) (by change 0 < m 4; omega) layout.room word (by decide)
      exact digit_run layout h tag count mag
    | zero =>
      apply nonpositive (k := 9) (by change ¬ 0 < m 4; omega) layout.room (arms_ctrl ..)
        word (by decide) stable
      exact sign_run layout h tag (by simpa [push] using fit) size mag

end CVPRelease.Parse.Dynamic

#print axioms CVPRelease.Parse.Dynamic.dispatch_run
