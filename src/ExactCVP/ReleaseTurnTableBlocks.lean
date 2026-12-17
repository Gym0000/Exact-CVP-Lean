import ExactCVP.ReleaseTurnTableCode

/-! # Exact executions of the arithmetic blocks -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {X c Y h N f k n : ℕ}

structure Limits (W : Window) (X c Y h N : ℕ) : Prop where
  room : 256 < W.hi
  left : X+2*c ≤ W.hi
  right : Y+2*h ≤ W.hi
  repeatBound : N ≤ W.hi
  pairs : c*h ≤ W.hi
  total : count c h N ≤ W.hi

theorem limits (hf : 258 ≤ f) : Limits (window X c Y h N f) X c Y h N := by
  constructor <;> simp only [window] <;> omega

/-- The request is ready in three scratch registers. -/
structure Ready (W : Window) (r : Request) (s : Memory) : Prop where
  tag : s 23 = (r.kind:ℤ)
  first : s 24 = (r.x:ℤ)
  second : s 25 = (r.y:ℤ)
  kindBound : r.kind ≤ W.hi
  xBound : r.x ≤ W.hi
  yBound : r.y ≤ W.hi

theorem start_exact (lim : Limits W X c Y h N) (endp : f ≤ W.hi)
    (args : Inputs X c Y h N s) (free : s 212 = (f:ℤ)) :
    ∃ u, ExactRun W (block startOps) s u 4 {20,21,22,150} ∧
      u 20 = 1 ∧ u 21 = (c:ℤ) ∧ u 22 = 0 ∧ u 150 = (f:ℤ) := by
  have room := lim.room
  have wc : addressBits c ≤ (W.env 0).width := address_word (show c ≤ W.hi by have := lim.left; omega)
  have wf : addressBits f ≤ (W.env 0).width := address_word endp
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.cold, free]
    omega
  have wr : writesIn {20,21,22,150} startOps s := by
    simp [startOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, args.cold, free]

theorem reset_exact (lim : Limits W X c Y h N)
    (args : Inputs X c Y h N s) (unit : s 20 = 1) :
    ∃ u, ExactRun W (block resetOps) s u 5 {21,22,151} ∧
      u 21 = ((c*h*N:ℕ):ℤ) ∧ u 22 = 0 ∧ u 151 = (count c h N:ℤ) := by
  have room := lim.room
  have total := lim.total
  unfold count at total
  have wc : addressBits c ≤ (W.env 0).width := address_word (show c ≤ W.hi by omega)
  have wh : addressBits h ≤ (W.env 0).width := address_word (show h ≤ W.hi by have := lim.right; omega)
  have wn : addressBits N ≤ (W.env 0).width := address_word lim.repeatBound
  have wch := address_word lim.pairs
  have wchN := address_word (show c*h*N ≤ W.hi by omega)
  have w1 := address_word (show c+1 ≤ W.hi by omega)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at wch wchN w1
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W resetOps s := by
    simp [resetOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.cold, args.hot, args.copies, unit,
      wch, wchN, w1]
    omega
  have wr : writesIn {21,22,151} resetOps s := by
    simp [resetOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [resetOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, args.cold, args.hot,
    args.copies, unit, count]

theorem advance_exact (room : 256 < W.hi) (hj : n+1 ≤ W.hi) (hk : k ≤ W.hi)
    (unit : s 20 = 1) (left : s 21 = ((n+1:ℕ):ℤ)) (index : s 22 = (k:ℤ)) :
    ∃ u, ExactRun W (block advanceOps) s u 2 {21,22} ∧ u 21 = (n:ℤ) ∧
      u 22 = ((k+1:ℕ):ℤ) := by
  have wk : addressBits k ≤ (W.env 0).width := address_word hk
  have wj := address_word hj
  simp only [Nat.cast_add, Nat.cast_one] at wj
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, unit, left, index, wj]
    omega
  have wr : writesIn {21,22} advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, unit, left, index]

theorem zero_exact (room : 256 < W.hi) (s : Memory) :
    ∃ u, ExactRun W (block zeroOps) s u 3 (rg 23 4) ∧ Ready W fallback u := by
  have safe : safeBlock W zeroOps s := by
    simp [zeroOps, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses]
    omega
  have wr : writesIn (rg 23 4) zeroOps s := by
    simp [zeroOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, fallback]

theorem direct_exact (lim : Limits W X c Y h N) (hk : k < c)
    (args : Inputs X c Y h N s) (index : s 22 = (k:ℤ)) :
    ∃ u, ExactRun W (block directOps) s u 4 (rg 23 4) ∧ Ready W (direct X k) u := by
  have room := lim.room
  have size := lim.left
  have wx : addressBits X ≤ (W.env 0).width := address_word (show X ≤ W.hi by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (show k ≤ W.hi by omega)
  have ww := address_word (show k+k ≤ W.hi by omega)
  rw [Nat.cast_add] at ww
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W directOps s := by
    simp [directOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.coldBase, index, ww]
    omega
  have wr : writesIn (rg 23 4) directOps s := by
    simp [directOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [directOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    args.coldBase, index, direct, two_mul] <;> omega

end CVPRelease.TurnTable
