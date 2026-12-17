import ExactCVP.ReleaseCorrSpaceLayout

/-! # Exact execution of the 24 direct instructions -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (Op SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {m n K R w : ℕ} {p : Plan} {u v : Memory}

structure Passed (p : Plan) (m n K R : ℕ) (u : Memory) : Prop where
  rows : u 100 = ↑m
  cols : u 101 = ↑n
  number : u 106 = ↑K
  budget : u 107 = ↑p.cap
  input : u 108 = ↑p.roots
  count : u 109 = ↑R
  output : u 110 = ↑p.free

structure Reserved (p : Plan) (m n K R : ℕ) (u : Memory) extends Passed p m n K R u where
  base : u 102 = ↑(p.base n R)
  matrix : u 103 = ↑(p.x n K R)

structure Prepared (p : Plan) (m n K R : ℕ) (u : Memory) : Prop where
  ports : CorrInit.Ports (p.config m n K R) m n K u
  extra : Extra p m n K R u

theorem Prepared.keep (h : Prepared p m n K R u)
    (fr : ∀ i, 100 ≤ i → i < 112 → v i = u i) : Prepared p m n K R v := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals rw [fr _ (by decide) (by decide)]
  · exact h.ports.rows
  · exact h.ports.cols
  · exact h.ports.base
  · exact h.ports.matrix
  · exact h.ports.target
  · exact h.ports.moves
  · exact h.ports.number
  · exact h.ports.budget
  · exact h.extra.input
  · exact h.extra.count
  · exact h.extra.output
  · exact h.extra.next

theorem pass_exact (h : Bounds p m n K R) (a : Args p m n K R u) :
    ∃ v, ExactRun (p.window m n K R w) (block passOps) u v 8 setupWrites ∧
      Passed p m n K R v := by
  let W := p.window m n K R w
  have ⟨hi, hf, hr, hm, hn, hk⟩ := h.limits w
  change 256 < W.hi at hi
  have small (i : ℕ) (le : i ≤ W.hi) : addressBits i ≤ (W.env 0).width := address_word le
  have mw := small _ hm
  have nw := small _ hn
  have kw := small _ hk
  have rwid := small _ hr
  have fw := small _ hf
  have cw : addressBits p.cap ≤ (W.env 0).width :=
    data_word (z := ↑p.cap) (show p.cap.size ≤ w + p.cap.size + R.size by omega)
  have sw : addressBits R ≤ (W.env 0).width :=
    data_word (z := ↑R) (show R.size ≤ w + p.cap.size + R.size by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W passOps u := by
    simp [passOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, a.rows, a.cols, a.number, a.budget,
      a.input, a.count, a.free]
    omega
  have wr : writesIn setupWrites passOps u := by
    simp [passOps, writesIn, lower, Op.writeAddress, mem_setupWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [passOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    a.rows, a.cols, a.number, a.budget, a.input, a.count, a.free]

/-- Every arithmetic intermediate is bounded by the new frontier.
Only the factor R itself needs an independent width allowance. -/
theorem reserve_exact (h : Bounds p m n K R) (a : Args p m n K R u)
    (b : Passed p m n K R u) :
    ∃ v, ExactRun (p.window m n K R w) (block reserveOps) u v 10 setupWrites ∧
      Reserved p m n K R v := by
  let W := p.window m n K R w
  have ⟨hi, hf, _, _, hn, hk⟩ := h.limits w
  change 256 < W.hi at hi
  have lim : p.current n K R ≤ W.hi := by
    have := p.order m n K R
    change p.current n K R ≤ p.stop m n K R
    omega
  unfold Plan.current Plan.base at lim
  have small (i : ℕ) (le : i ≤ W.hi) : bits (i : ℤ) ≤ (W.env 0).width := address_word le
  have sw : addressBits R ≤ (W.env 0).width :=
    data_word (z := ↑R) (show R.size ≤ w + p.cap.size + R.size by omega)
  have nw : addressBits n ≤ (W.env 0).width := small _ hn
  have kw : addressBits K ≤ (W.env 0).width := small _ hk
  have fw : addressBits p.free ≤ (W.env 0).width := small _ hf
  have one : bits (1 : ℤ) ≤ (W.env 0).width := small 1 (by omega)
  have ten : bits (10 : ℤ) ≤ (W.env 0).width := small 10 (by omega)
  have answer := small (R*n) (by omega)
  have base := small (p.free + R*n) (by omega)
  have num := small (K+1) (by omega)
  have desc := small (p.free + R*n + (K+1)) (by omega)
  have coeff := small (p.free + R*n + (K+1) + 10) (by omega)
  have prod := small ((K+1)*n) (by omega)
  have cp := small (p.free + R*n + (K+1) + 10 + (K+1)*n) lim
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    at answer base num desc coeff prod cp
  have safe : safeBlock W reserveOps u := by
    simp [reserveOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, a.cols, a.number, a.count, a.free]
    omega
  have wr : writesIn setupWrites reserveOps u := by
    simp [reserveOps, writesIn, lower, Op.writeAddress, mem_setupWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  all_goals simp [reserveOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    b.rows, b.cols, b.number, b.budget, b.input, b.count, b.output,
    a.cols, a.number, a.count, a.free, Plan.x, Plan.current, Plan.base]

theorem end_exact (h : Bounds p m n K R) (a : Args p m n K R u)
    (b : Reserved p m n K R u) :
    ∃ v, ExactRun (p.window m n K R w) (block endOps) u v 6 setupWrites ∧
      Prepared p m n K R v := by
  let W := p.window m n K R w
  have ⟨hi, _, _, hm, hn, hk⟩ := h.limits w
  change 256 < W.hi at hi
  have lim : p.x n K R + m*n + m + n + K*n ≤ W.hi := le_rfl
  have small (i : ℕ) (le : i ≤ W.hi) : bits (i : ℤ) ≤ (W.env 0).width := address_word le
  have mw : addressBits m ≤ (W.env 0).width := small _ hm
  have nw : addressBits n ≤ (W.env 0).width := small _ hn
  have kw : addressBits K ≤ (W.env 0).width := small _ hk
  have xw : addressBits (p.x n K R) ≤ (W.env 0).width := small (p.x n K R) (by omega)
  have matrix := small (m*n) (by omega)
  have target := small (p.x n K R + m*n) (by omega)
  have gap := small (p.x n K R + m*n + m) (by omega)
  have table := small (p.x n K R + m*n + m + n) (by omega)
  have moves := small (K*n) (by omega)
  simp only [Nat.cast_add, Nat.cast_mul] at matrix target gap table moves
  have safe : safeBlock W endOps u := by
    simp [endOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, a.rows, a.cols, a.number, b.matrix]
    omega
  have wr : writesIn setupWrites endOps u := by
    simp [endOps, writesIn, lower, Op.writeAddress, mem_setupWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩⟩
  all_goals simp [endOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    b.rows, b.cols, b.number, b.budget, b.input, b.count, b.output, b.base, b.matrix,
    a.rows, a.cols, a.number, Plan.config, Plan.stop, Plan.table, Plan.gap, Plan.y]

theorem setup_exact (h : Bounds p m n K R) (a : Args p m n K R u) :
    (∃ v, ExactRun (p.window m n K R w) setupText u v 24 setupWrites ∧ Prepared p m n K R v) ∧
    Observed setupText u (List.replicate 24 none) := by
  obtain ⟨s, first, pass⟩ := pass_exact (w := w) h a
  have a' := a.keep (v := s) fun i lo hi => first.frame i (by rw [mem_setupWrites]; omega)
  obtain ⟨y, mid, reserve⟩ := reserve_exact (w := w) h a' pass
  have a'' := a'.keep (v := y) fun i lo hi => mid.frame i (by rw [mem_setupWrites]; omega)
  obtain ⟨z, last, out⟩ := end_exact (w := w) h a'' reserve
  have o₁ : Observed (block passOps) u (List.replicate 8 none) :=
    Observed.ops _ (by simp [passOps, lower]) rfl
  have o₂ : Observed (block reserveOps) s (List.replicate 10 none) :=
    Observed.ops _ (by simp [reserveOps, lower]) rfl
  have o₃ : Observed (block endOps) y (List.replicate 6 none) :=
    Observed.ops _ (by simp [endOps, lower]) rfl
  exact ⟨⟨z, first.seq (mid.seq last), out⟩, o₁.seq first rfl (o₂.seq mid rfl o₃)⟩

#print axioms setup_exact

end CVPRelease.CorrSpace
