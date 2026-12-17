import ExactCVP.ReleaseSpineRisePath

/-! # Dynamic footprints for the two released Setup loops -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

open Setup
variable {lo hi j k L : ℕ} {u v w : Memory} {W : Window} {E F : Finset ℕ}
  {x y : Text} {r : Fin 256} {P : Program} {e : State}

/-- Keep the same witness for the machine path and the postcondition. -/
def Exec (W : Window) (lo hi : ℕ) (E : Finset ℕ) (x : Text)
    (u : Memory) (k : ℕ) (post : Memory → Prop) : Prop :=
  ∃ v, Path W lo hi E x u v k ∧ post v

variable {Q R : Memory → Prop}

theorem Exec.block (ops : Ops) (safe : safeBlock W ops u) (wr : writesIn E ops u)
    (ok : VarianceRAM.checked (CenterRAM.image (block ops)) = true)
    (small : (CenterRAM.image (block ops)).all Path.low = true) (out : Q (evalBlock ops u)) :
    Exec W lo hi E (LinftySVP.Layered.block ops) u ops.length Q :=
  ⟨_, Path.blockPath ops safe wr ok small, out⟩

theorem Exec.lift (a : Exec W lo hi E x u j Q) (sub : E ⊆ F)
    (post : ∀ v, SameOutside E u v → Q v → R v) : Exec W lo hi F x u j R := by
  obtain ⟨v,h,o⟩ := a
  exact ⟨v,h.mono sub,post v h.frame o⟩

theorem Exec.follow (a : Exec W lo hi E x u j Q) (sub : E ⊆ F)
    (next : ∀ v, SameOutside E u v → Q v → Exec W lo hi F y v k R) :
    Exec W lo hi F (.seq x y) u (j+k) R := by
  obtain ⟨v,h,o⟩ := a
  obtain ⟨w,b,last⟩ := next v h.frame o
  exact ⟨w,(h.mono sub).seq b,last⟩

theorem Exec.countdown {n : ℕ} {I : ℕ → Memory → Prop}
    (room : 256 < W.hi) (ctrl : ctl ∈ E) (init : I n u)
    (guard : ∀ t m, I t m → (0 < m r.val ↔ t ≠ 0) ∧ bits (m r.val) ≤ (W.env 0).width)
    (body : ∀ t m, I (t+1) m → Exec W lo hi E x m k (fun v => I t (v.update ctl 1)))
    (done : ∀ m, I 0 m → Q (m.update ctl 1)) :
    Exec W lo hi E (.whilePos r x) u (n*(k+3)+3) Q := by
  induction n generalizing u with
  | zero =>
    obtain ⟨test, wd⟩ := guard 0 u init
    have off : ¬ 0 < u r.val := fun h => test.mp h rfl
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, Path.done room ctrl off wd, done _ init⟩
  | succ t ih =>
    obtain ⟨test, wd⟩ := guard (t+1) u init
    obtain ⟨v, h, next⟩ := body t u init
    obtain ⟨z, tail, out⟩ := ih next
    rw [show (t+1)*(k+3)+3 = 1+k+2+(t*(k+3)+3) by rw [Nat.succ_mul]; omega]
    exact ⟨z, Path.more room ctrl (test.mpr (Nat.succ_ne_zero _)) wd h tail, out⟩

variable {n : ℕ}

private def Halves (total k : ℕ) (m : Memory) : Prop :=
  ∃ x a : ℕ, m 20 = (x : ℤ) ∧ m 21 = (a : ℤ) ∧ x.size = k ∧ a + k = total

theorem sizePath (room : 256 < W.hi) (wide : n.size ≤ (W.env 0).width) (val : u 20 = (n : ℤ)) :
    Exec W lo hi loopWrites sizeText u (1+(n.size*7+3)) (fun v => v 21 = (n.size : ℤ)) := by
  have start := Build.const_run (E := loopWrites) (m := u) r[21] 0 room
    (by decide) (Nat.zero_le _)
  have initial : Exec W lo hi loopWrites (.atom (.const r[21] 0)) u 1 (Halves n.size n.size) :=
    ⟨_, Path.direct start rfl rfl, n, 0, by simp [Finsupp.update_apply, val], by simp,
      rfl, zero_add _⟩
  apply initial.follow (Finset.Subset.refl _)
  intro v _ init
  apply Exec.countdown (k := 4) (I := Halves n.size) room (by decide) init
  · rintro t m ⟨x, a, vx, _, len, sum⟩
    change (0 < m 20 ↔ t ≠ 0) ∧ bits (m 20) ≤ _
    rw [vx, bits_nat, Int.natCast_pos, ← Nat.size_pos, len]
    omega
  · rintro t m ⟨x, a, vx, va, len, sum⟩
    have pos : 0 < x := Nat.size_pos.mp (by omega)
    have hx : addressBits x ≤ (W.env 0).width := by change x.size ≤ _; omega
    have ha : addressBits a ≤ (W.env 0).width := (size_self a).trans (by omega)
    have one := WarmTargets.one_width W
    have two : bits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
    refine Exec.block halveOps ?_ ?_ rfl rfl ?_
    · simp [halveOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
        memoryAddresses, Finsupp.update_apply, vx, va, hx, ha, one, two]
      omega
    · simp [halveOps, writesIn, Named.Op.lower, opWrite, loopWrites]
    · refine ⟨x/2, a+1, ?_, ?_, by have := size_half pos; omega, by omega⟩ <;>
        simp [halveOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
          show ctl = 256 from rfl, vx, va]
  · rintro m ⟨x, a, _, va, _, sum⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, va, ← sum]

private def Doubles (total k : ℕ) (m : Memory) : Prop :=
  k ≤ total ∧ m 20 = (k : ℤ) ∧ m 21 = ((2^(total-k) : ℕ) : ℤ)

theorem powPath (room : 256 < W.hi) (wide : n+1 ≤ (W.env 0).width)
    (val : u 20 = (n : ℤ)) :
    Exec W lo hi loopWrites powText u (1+(n*6+3)) (fun v => v 21 = ((2^n : ℕ) : ℤ)) := by
  have one := WarmTargets.one_width W
  have start := Build.const_run (E := loopWrites) (m := u) r[21] 1 room (by decide) one
  have initial : Exec W lo hi loopWrites (.atom (.const r[21] 1)) u 1 (Doubles n n) :=
    ⟨_, Path.direct start rfl rfl, le_rfl, by simp [Finsupp.update_apply, val], by simp⟩
  apply initial.follow (Finset.Subset.refl _)
  intro v _ init
  apply Exec.countdown (k := 3) (I := Doubles n) room (by decide) init
  · rintro t m ⟨le, vx, _⟩
    change (0 < m 20 ↔ t ≠ 0) ∧ bits (m 20) ≤ _
    rw [vx, bits_nat]
    exact ⟨by omega, (size_self t).trans (by omega)⟩
  · rintro t m ⟨le, vx, va⟩
    have hx : bits ((t : ℤ)+1) ≤ (W.env 0).width := by
      have h : bits ((t+1 : ℕ) : ℤ) ≤ (W.env 0).width := (size_self _).trans (by omega)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hp : bits ((2 : ℤ)^(n-(t+1))) ≤ (W.env 0).width := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, bits_nat, Nat.size_pow]
      omega
    refine Exec.block doubleOps ?_ ?_ rfl rfl ?_
    · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
        memoryAddresses, Finsupp.update_apply, vx, va, hx, hp, one]
      omega
    · simp [doubleOps, writesIn, Named.Op.lower, opWrite, loopWrites]
    · refine ⟨by omega, ?_, ?_⟩
      · simp [doubleOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
          show ctl = 256 from rfl, vx]
      · rw [show n-t = n-(t+1)+1 by omega, pow_succ]
        simp [doubleOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
          show ctl = 256 from rfl, va, mul_two]
  · rintro m ⟨_, _, va⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, va]

#print axioms sizePath
#print axioms powPath

end CVPRelease.SpineRise
