import ExactCVP.ReleaseSetupCounters

/-! Exact-step refinements of the two physical counters, including all transfers. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open Setup

/-- Keep a specified instruction count through composition, before forgetting it in Runs. -/
def Exact (W : Window) (t : Text) (m : Memory) (k : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ u, Steps W t m u k ∧ post u ∧ SameOutside E m u ∧ PrefixIn t m k E

namespace Exact

variable {W : Window} {m : Memory} {s t : Text} {i j : ℕ}
  {E F : Finset ℕ} {P Q : Memory → Prop}

theorem runs (h : Exact W t m i E P) : Runs W t m i E P := by
  obtain ⟨u, path, value, frame, pre⟩ := h
  exact ⟨u, i, path, le_rfl, value, frame, pre⟩

theorem block (ops : Ops) (safe : safeBlock W ops m) (wr : writesIn E ops m)
    (out : P (evalBlock ops m)) :
    Exact W (LinftySVP.Layered.block ops) m ops.length E P :=
  ⟨_, Steps.block ops safe, out, evalBlock_frame wr, prefixIn_block ops safe wr⟩

theorem lift (h : Exact W t m i E P) (sub : E ⊆ F)
    (value : ∀ u, SameOutside E m u → P u → Q u) :
    Exact W t m i F Q := by
  obtain ⟨u, path, out, fr, pre⟩ := h
  exact ⟨_, path, value _ fr out, fr.mono sub, prefixIn_mono pre sub⟩

theorem seq (h : Exact W s m i E P)
    (next : ∀ u, SameOutside E m u → P u → Exact W t u j E Q) :
    Exact W (.seq s t) m (i+j) E Q := by
  obtain ⟨u, path, out, fr, pre⟩ := h
  obtain ⟨v, rest, value, last, pre'⟩ := next u fr out
  exact ⟨v, path.seq rest, value, fr.trans last,
    prefixIn_mono (prefixIn_seq path pre pre') (Finset.union_subset (Finset.Subset.refl _)
      (Finset.Subset.refl _))⟩

/-- Each positive test executes the full body, then writes the control word
and jumps back. The last negative test also executes its two-instruction transfer. -/
theorem loop {r : Fin 256} {n : ℕ} {I : ℕ → Memory → Prop}
    (room : 256 < W.hi) (ctrl : ctl ∈ E) (init : I n m)
    (guard : ∀ k u, I k u → (0 < u r.val ↔ k ≠ 0) ∧ bits (u r.val) ≤ (W.env 0).width)
    (body : ∀ k u, I (k+1) u → Exact W t u i E (fun v => I k (v.update ctl 1)))
    (done : ∀ u, I 0 u → P (u.update ctl 1)) :
    Exact W (.whilePos r t) m (n*(i+3)+3) E P := by
  induction n generalizing m with
  | zero =>
    obtain ⟨test, w⟩ := guard 0 m init
    have off : ¬ 0 < m r.val := fun h => test.mp h rfl
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, Steps.whileDone off room w, done _ init, (SameOutside.refl E m).update ctrl 1,
      prefixIn_whileDone off ctrl⟩
  | succ k ih =>
    obtain ⟨test, w⟩ := guard (k+1) m init
    have on := test.mpr (Nat.succ_ne_zero _)
    obtain ⟨u, path, next, fr, pre⟩ := body k m init
    obtain ⟨v, rest, out, last, pre'⟩ := ih next
    rw [show (k+1)*(i+3)+3 = 1+i+2+(k*(i+3)+3) by rw [Nat.succ_mul]; omega]
    exact ⟨v, Steps.whileMore on room w path rest, out, (fr.update ctrl 1).trans last,
      prefixIn_whileMore on ctrl path pre pre'⟩

end Exact

variable {W : Window} {m : Memory} {n : ℕ}

private theorem start {z : ℤ} (room : 256 < W.hi) (wide : bits z ≤ (W.env 0).width)
    (val : m 20 = (n : ℤ)) :
    Exact W (.atom (.const r[21] z)) m 1 loopWrites (fun u => u 20 = (n : ℤ) ∧ u 21 = z) := by
  let op : Named.Op (Fin 256) := .const r[21] z
  have safe : safeOp W m (op.lower bank 0) := by
    simp [op, safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, wide]
    omega
  have wr : (op.lower bank 0).writeAddress m ∈ loopWrites := by
    simp [op, Named.Op.lower, Op.writeAddress, loopWrites]
  refine ⟨_, Steps.atom op (by simp [op, Named.Op.lower]) safe, ?_, ?_, prefixIn_atom op wr⟩
  · simp [op, Named.Op.lower, Op.eval, Finsupp.update_apply, val]
  · exact (SameOutside.refl loopWrites m).update (by simp [loopWrites]) z

private def Half (total k : ℕ) (u : Memory) : Prop :=
  ∃ x a : ℕ, u 20 = (x : ℤ) ∧ u 21 = (a : ℤ) ∧ x.size = k ∧ a + k = total

theorem size_exact (room : 256 < W.hi) (wide : n.size ≤ (W.env 0).width)
    (val : m 20 = (n : ℤ)) :
    Exact W sizeText m (1+(n.size*7+3)) loopWrites (fun u => u 21 = (n.size : ℤ)) := by
  apply (start (z := 0) room (Nat.zero_le _) val).seq
  intro u _ hu
  apply Exact.loop (i := 4) (I := Half n.size) (n := n.size) room (by decide)
    ⟨n, 0, hu.1, hu.2, rfl, zero_add _⟩
  · rintro k s ⟨x, a, vx, _, len, sum⟩
    change (0 < s 20 ↔ k ≠ 0) ∧ bits (s 20) ≤ _
    rw [vx, bits_nat, Int.natCast_pos, ← Nat.size_pos, len]
    omega
  · rintro k s ⟨x, a, vx, va, len, sum⟩
    have pos : 0 < x := Nat.size_pos.mp (by omega)
    have hx : addressBits x ≤ (W.env 0).width := by change x.size ≤ _; omega
    have ha : addressBits a ≤ (W.env 0).width := (size_self a).trans (by omega)
    have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have two : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
    apply Exact.block halveOps
    · simp [halveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        operands, memoryAddresses, Finsupp.update_apply, vx, va, hx, ha, one, two]
      omega
    · simp [halveOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
    · refine ⟨x/2, a+1, ?_, ?_, by have := size_half pos; omega, by omega⟩ <;>
        simp [halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
          show ctl = 256 from rfl, vx, va]
  · rintro s ⟨x, a, _, va, _, sum⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, va, ← sum]

private def Double (total k : ℕ) (u : Memory) : Prop :=
  k ≤ total ∧ u 20 = (k : ℤ) ∧ u 21 = ((2^(total-k) : ℕ) : ℤ)

theorem pow_exact (room : 256 < W.hi) (wide : n+1 ≤ (W.env 0).width)
    (val : m 20 = (n : ℤ)) :
    Exact W powText m (1+(n*6+3)) loopWrites (fun u => u 21 = ((2^n : ℕ) : ℤ) ∧ u 256 = 1) := by
  have one : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  apply (start room one val).seq
  intro u _ hu
  apply Exact.loop (i := 3) (I := Double n) (n := n) room (by decide)
    ⟨le_rfl, hu.1, by simp [hu.2]⟩
  · rintro k s ⟨le, vx, _⟩
    change (0 < s 20 ↔ k ≠ 0) ∧ bits (s 20) ≤ _
    rw [vx, bits_nat]
    exact ⟨by omega, (size_self k).trans (by omega)⟩
  · rintro k s ⟨le, vx, va⟩
    have hx : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
      have h : bits ((k+1 : ℕ) : ℤ) ≤ (W.env 0).width := (size_self _).trans (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hp : bits ((2 : ℤ)^(n-(k+1))) ≤ (W.env 0).width := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, bits_nat, Nat.size_pow]
      omega
    apply Exact.block doubleOps
    · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        operands, memoryAddresses, Finsupp.update_apply, vx, va, hx, hp, one]
      omega
    · simp [doubleOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
    · refine ⟨by omega, ?_, ?_⟩
      · simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
          show ctl = 256 from rfl, vx]
      · rw [show n-k = n-(k+1)+1 by omega, pow_succ]
        simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
          show ctl = 256 from rfl, va, mul_two]
  · rintro s ⟨_, _, va⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, va]

end CVPRelease.ForestArgs
