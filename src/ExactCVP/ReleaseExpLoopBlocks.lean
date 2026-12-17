import ExactCVP.ReleaseExpLoopBounds

/-!
# Straight-line fragments

Keep the exact step count when composing the physical blocks. This gives
the library's bounded Runs judgment with the same witness for the prefix,
frame, and returned value.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

def Exact (W : Window) (t : Text) (m : Memory) (steps : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ n, Steps W t m n steps ∧ post n ∧ SameOutside E m n ∧ PrefixIn t m steps E

namespace Exact

variable {W : Window} {m : Memory} {t s : Text} {l j : ℕ}
  {E F G : Finset ℕ} {post next : Memory → Prop}

theorem runs (p : Exact W t m l E post) : Runs W t m l E post := by
  obtain ⟨n, path, res, fr, wr⟩ := p
  exact ⟨n, l, path, le_rfl, res, fr, wr⟩

theorem of_block (ops : Ops) (safe : safeBlock W ops m) (wr : writesIn E ops m)
    (value : post (evalBlock ops m)) :
    Exact W (block ops) m ops.length E post :=
  ⟨_, Steps.block ops safe, value, evalBlock_frame wr, prefixIn_block ops safe wr⟩

theorem seq (p : Exact W t m l E post) (left : E ⊆ G) (right : F ⊆ G)
    (q : ∀ n, SameOutside E m n → post n → Exact W s n j F next) :
    Exact W (.seq t s) m (l + j) G next := by
  obtain ⟨n, path, res, fr, wr⟩ := p
  obtain ⟨o, tail, value, last, rest⟩ := q n fr res
  exact ⟨o, path.seq tail, value, (fr.mono left).trans (last.mono right),
    prefixIn_mono (prefixIn_seq path wr rest) (Finset.union_subset left right)⟩

end Exact

/-- At the test, exactly i updates have finished and j are still due. -/
structure Head (u v : ℤ) (k h i j : ℕ) (m : Memory) : Prop where
  inputs : Inputs m u v k h
  fields : Fields m (partialSum u v i)
  one : m 25 = 1
  remaining : m 26 = (j : ℤ)
  total : i + j = k

variable {W : Window} {m : Memory} {u v : ℤ} {k h i j b w : ℕ}

theorem Head.control (s : Head u v k h i j m) :
    Head u v k h i j (m.update ctl 1) := by
  have c : ctl = 256 := rfl
  refine ⟨s.inputs.frame ((SameOutside.refl writes m).update (by simp [c]) 1),
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, s.total⟩
  all_goals simp [c, Finsupp.update_apply, s.fields.num, s.fields.den, s.fields.power,
    s.fields.index, s.one, s.remaining]

theorem init_exact (room : 256 < W.hi) (wide : w ≤ (W.env 0).width)
    (x : Inputs m u v k h) (size : InputBits w u v k h) :
    Exact W (block initOps) m 6 sumWrites (Head u v k h 0 k) := by
  have hk : addressBits k ≤ (W.env 0).width := size.count.trans wide
  have h1 : bits (1 : ℤ) ≤ (W.env 0).width := by
    change 1 ≤ _
    have := input_width size
    omega
  have h0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.of_block initOps
  · simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, x.count, h0, h1, hk]
    omega
  · simp [initOps, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, Nat.zero_add k⟩
    all_goals simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      x.numerator, x.denominator, x.count, x.dyadic, partialSum, ExpSum.start]

/-- Safety of all seven instructions, including reads of transient products. -/
theorem step_safe {a : ExpSum} (room : 256 < W.hi)
    (wide : max w b ≤ (W.env 0).width) (x : Inputs m u v k h)
    (size : InputBits w u v k h) (one : m 25 = 1) (f : Fields m a)
    (hu : 0 ≤ u) (hv : 0 < v) (valid : Valid i a)
    (cur : FieldBits b a) (next : FieldBits b (a.step u v)) :
    safeBlock W stepOps m := by
  obtain ⟨ht, hn⟩ := step_products hu hv valid next
  have hi : bits (a.index + 1) ≤ b := next.index
  have hf : bits (a.power * u) ≤ b := next.power
  have h1 : bits (1 : ℤ) ≤ (W.env 0).width := by
    change 1 ≤ _
    have := input_width size
    omega
  have hw := (le_max_left w b).trans wide
  have hb := (le_max_right w b).trans wide
  have hk : addressBits k ≤ (W.env 0).width := size.count.trans hw
  simp [stepOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, x.numerator, x.denominator, x.count,
    f.num, f.den, f.power, f.index, one, h1, size.numerator.trans hw, size.denominator.trans hw,
    hk, cur.num.trans hb, cur.den.trans hb, cur.power.trans hb,
    cur.index.trans hb, ht.trans hb, hn.trans hb, hi.trans hb, hf.trans hb]
  omega

/-- The actual body takes the machine from one loop head to the next,
before the back edge updates the control register. -/
theorem step_exact (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (s : Head u v k h i (j+1) m) :
    Exact W (block stepOps) m 7 sumWrites (Head u v k h (i+1) j) := by
  have total := s.total
  have valid := partialSum_valid hu hv i
  have next := bound (i+1) (by omega)
  rw [partialSum] at next
  have safe := step_safe room wide s.inputs size s.one s.fields hu hv valid
    (bound i (by omega)) next
  have sub : (k : ℤ) - ((partialSum u v i).index + 1) = j := by
    rw [valid.index]
    omega
  apply Exact.of_block stepOps safe
  · simp [stepOps, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, by omega⟩
    all_goals simp [stepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      s.inputs.numerator, s.inputs.denominator, s.inputs.count, s.inputs.dyadic,
      s.fields.num, s.fields.den, s.fields.power, s.fields.index, s.one, sub,
      partialSum, ExpSum.step]

/-- The standalone rounder preserves the four fields and leaves its divisor. -/
structure Rounded (h : ℕ) (a : ExpSum) (m : Memory) : Prop where
  fields : Fields m a
  answer : m 20 = (Series.round h a : ℤ)
  divisor : m 26 = 2 * a.num
  outputBits : bits (m 20) ≤ h + 1

theorem round_exact {a : ExpSum} (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (dyadic : m 203 = scale h) (hs : bits (scale h) ≤ w)
    (f : Fields m a) (size : FieldBits b a) (hd : 0 < a.den) (hn : a.den ≤ a.num) :
    Exact W roundText m 4 {20, 26} (Rounded h a) := by
  obtain ⟨prod, dividend, divisor⟩ := round_products hs size
  have sn := size.num
  have sd := size.den
  have safe : safeBlock W roundOps m := by
    simp [roundOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, dyadic, f.num, f.den]
    omega
  have ans : evalBlock roundOps m 20 = (Series.round h a : ℤ) := by
    simp [roundOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dyadic,
      f.num, f.den, round_eq h hd hn]
  apply Exact.of_block roundOps safe
  · simp [roundOps, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ans, ?_, by rw [ans]; exact round_bits h hd hn⟩
    all_goals simp [roundOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      f.num, f.den, f.power, f.index, two_mul]

theorem round_runs {a : ExpSum} (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (dyadic : m 203 = scale h) (hs : bits (scale h) ≤ w)
    (f : Fields m a) (size : FieldBits b a) (hd : 0 < a.den) (hn : a.den ≤ a.num) :
    Runs W roundText m 4 {20, 26} (Rounded h a) :=
  (round_exact room wide dyadic hs f size hd hn).runs

end CVPRelease.ExpLoop
