import ExactCVP.ReleaseTurnTableBlocks

/-! # Recover both pointer offsets from one trial index -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {X c Y h N k : ℕ}

theorem digits (hk : k < c*h*N) : 0 < N ∧ 0 < h ∧ k/N < c*h ∧ k/N/h < c ∧ k/N%h < h := by
  have pos := Nat.pos_of_ne_zero (show N ≠ 0 by rintro rfl; simp at hk)
  have pair := (Nat.div_lt_iff_lt_mul pos).mpr hk
  have ph := Nat.pos_of_ne_zero (show h ≠ 0 by rintro rfl; simp at pair)
  exact ⟨pos, ph, pair, (Nat.div_lt_iff_lt_mul ph).mpr pair, Nat.mod_lt _ ph⟩

theorem split_exact (lim : Limits W X c Y h N) (hk : k < c*h*N)
    (args : Inputs X c Y h N s) (index : s 22 = (k:ℤ)) :
    ∃ u, ExactRun W (block splitOps) s u 4 (rg 23 4) ∧
      u 24 = ((k/N/h:ℕ):ℤ) ∧ u 25 = ((k/N%h:ℕ):ℤ) := by
  obtain ⟨_, _, hq, hi, _⟩ := digits hk
  have room := lim.room
  have total := lim.total
  unfold count at total
  have wk : addressBits k ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits N ≤ (W.env 0).width := address_word lim.repeatBound
  have wh : addressBits h ≤ (W.env 0).width := address_word (by have := lim.right; omega)
  have wq : bits ((k:ℤ)/N) ≤ (W.env 0).width := by
    rw [← Int.natCast_ediv]
    exact address_word (hq.le.trans lim.pairs)
  have wi : bits ((k:ℤ)/N/h) ≤ (W.env 0).width := by
    rw [← Int.natCast_ediv, ← Int.natCast_ediv]
    exact address_word (by omega)
  have wp : bits ((k:ℤ)/N/h*h) ≤ (W.env 0).width := by
    rw [← Int.natCast_ediv, ← Int.natCast_ediv, ← Nat.cast_mul]
    exact address_word ((Nat.div_mul_le_self ..).trans (hq.le.trans lim.pairs))
  have safe : safeBlock W splitOps s := by
    simp [splitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.copies, args.hot, index, wq, wi, wp]
    omega
  have wr : writesIn (rg 23 4) splitOps s := by
    simp [splitOps, writesIn, Named.Op.lower, writeAddress]
  have rem : (k:ℤ)/N - (k:ℤ)/N/h*h = ((k/N%h:ℕ):ℤ) := by
    rw [sub_eq_iff_eq_add', ← Int.natCast_ediv, ← Int.natCast_ediv, ← Nat.cast_mul,
      ← Nat.cast_add, Nat.mul_comm, Nat.div_add_mod]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [splitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, args.copies,
    args.hot, index, Int.natCast_ediv] at rem ⊢
  exact rem

theorem pointer_exact {i j : ℕ} (lim : Limits W X c Y h N) (hi : i < c) (hj : j < h)
    (args : Inputs X c Y h N s) (ix : s 24 = (i:ℤ)) (iy : s 25 = (j:ℤ)) :
    ∃ u, ExactRun W (block pointerOps) s u 5 (rg 23 4) ∧ Ready W (trial X Y i j) u := by
  have room := lim.room
  have left := lim.left
  have right := lim.right
  have wx : addressBits X ≤ (W.env 0).width := address_word (by omega)
  have wy : addressBits Y ≤ (W.env 0).width := address_word (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word (by omega)
  have wj : addressBits j ≤ (W.env 0).width := address_word (by omega)
  have xx := address_word (show i+i ≤ W.hi by omega)
  have yy := address_word (show j+j ≤ W.hi by omega)
  rw [Nat.cast_add] at xx yy
  have two : bits (2:ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have safe : safeBlock W pointerOps s := by
    simp [pointerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.coldBase, args.hotBase, ix, iy, xx, yy]
    omega
  have wr : writesIn (rg 23 4) pointerOps s := by
    simp [pointerOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [pointerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    args.coldBase, args.hotBase, ix, iy, trial, two_mul] <;> omega

theorem Inputs.keep {E : Finset ℕ} (args : Inputs X c Y h N s)
    (fr : SameOutside E s u) (safe : ∀ i, 115 ≤ i → i ≤ 132 → i ∉ E) :
    Inputs X c Y h N u := by
  constructor
  · exact (fr _ (safe _ (by decide) (by decide))).trans args.coldBase
  · exact (fr _ (safe _ (by decide) (by decide))).trans args.cold
  · exact (fr _ (safe _ (by decide) (by decide))).trans args.hotBase
  · exact (fr _ (safe _ (by decide) (by decide))).trans args.hot
  · exact (fr _ (safe _ (by decide) (by decide))).trans args.copies

theorem hot_exact (lim : Limits W X c Y h N) (hk : k < c*h*N)
    (args : Inputs X c Y h N s) (index : s 22 = (k:ℤ)) :
    ∃ u, ExactRun W hotText s u 9 (rg 23 4) ∧ Ready W (hotAt X Y h N k) u := by
  obtain ⟨_, _, _, hi, hj⟩ := digits hk
  obtain ⟨_, path, ix, iy⟩ := split_exact lim hk args index
  have next := args.keep path.frame (by intro i lo _; rw [mem_rg]; omega)
  obtain ⟨u, last, ready⟩ := pointer_exact lim hi hj next ix iy
  exact ⟨u, path.seq last, ready⟩

#print axioms hot_exact

end CVPRelease.TurnTable
