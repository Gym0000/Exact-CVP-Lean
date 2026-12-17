import ExactCVP.ReleaseScoreFoldStream

/-! # Two consecutive calls and a total coefficient pointer for Orient -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open LinftySVP.Algorithm (bits_sub_bound addressBits)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open RSA.Machine.Primitives

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {d : ℕ} {P : Program} {v : State}

/-- Register 223 is used only after both calls have returned absent. -/
def ZeroRow (W : Window) (n : ℕ) (s : Memory) : Prop :=
  ∃ r : ℕ, s 223 = (r : ℤ) ∧ Located W s (r, (0 : Coeff n))

theorem ZeroRow.keep (h : ZeroRow W n s) (fr : SameOutside clientWrites s y) :
    ZeroRow W n y := by
  obtain ⟨r, ptr, loc⟩ := h
  exact ⟨r, (fr 223 (by decide)).trans ptr, loc.keep fr⟩

theorem count_exact (room : 256 < W.hi) (s : Memory) :
    Traced W (block countOps) s (s.update 221 2) 1 clientWrites [none] := by
  have two : bits (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have safe : safeBlock W countOps s := by
    simp [countOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses, two]
    omega
  have writes : writesIn clientWrites countOps s := by
    simp [countOps, writesIn, lower, Op.writeAddress, mem_clientWrites]
  exact ⟨ExactRun.ofBlock countOps safe writes, rfl, Observed.ops _ (by simp [countOps, lower]) rfl⟩

theorem fallback_copy {r : ℕ} (room : 256 < W.hi) (one : s 224 = 1)
    (ptr : s 223 = (r : ℤ)) (bound : r ≤ W.hi) :
    Traced W (block fallbackOps) s (s.update 217 (r : ℤ)) 1 clientWrites [none] := by
  have wr : addressBits r ≤ (W.env 0).width := address_word bound
  have wo := one_fits room
  have safe : safeBlock W fallbackOps s := by
    simp [fallbackOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses,
      ptr, one, wr, wo]
    omega
  have writes : writesIn clientWrites fallbackOps s := by
    simp [fallbackOps, writesIn, lower, Op.writeAddress, mem_clientWrites, mem_updateWrites]
  have path := ExactRun.ofBlock fallbackOps safe writes
  have eq : evalBlock fallbackOps s = s.update 217 (r : ℤ) := by
    simp [fallbackOps, evalBlock, lower, Op.eval, one, ptr]
  rw [eq] at path
  exact ⟨path, rfl, Observed.ops _ (by simp [fallbackOps, lower]) rfl⟩

def finishTicks (present : Bool) : ℕ := if present then 1 else 4

def finishLog (present : Bool) : Log := if present then [none] else [none,none,none,none]

theorem fallback_exact (room : 256 < W.hi) (one : s 224 = 1) (win : Winner W w B t a s)
    (clean : a = none → ZeroRow W n s) :
    ∃ y, Traced W fallbackText s y (finishTicks a.isSome) clientWrites (finishLog a.isSome) ∧
      Winner W w B t a y ∧ Located W y ((y 217).toNat, (value a).getD 0) ∧
      (a = none → y 217 = s 223) := by
  cases a with
  | none =>
    have tag : s 216 = 0 := win.tag
    obtain ⟨r, ptr, loc⟩ := clean rfl
    have copy := fallback_copy room one ptr ((Nat.le_add_right ..).trans loc.finish)
    have path := trace_no (r := ⟨216, by decide⟩) (a := .skip)
      (by change ¬0 < s 216; omega) room
      (by change bits (s 216) ≤ _; rw [tag]; exact Nat.zero_le _) (by decide) copy
    have eq : ((s.update 217 (r : ℤ)).update ctl 1) 217 = (r : ℤ) := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply]
    refine ⟨_, path, Winner.empty ?_, ?_, fun _ => eq.trans ptr.symm⟩
    · simp [show ctl = 256 from rfl, Finsupp.update_apply, tag]
    · rw [eq, Int.toNat_natCast]
      exact loc.keep path.frame
  | some z =>
    have tag : s 216 = 1 := win.tag
    have path := trace_yes (r := ⟨216, by decide⟩) (b := block fallbackOps)
      (by change 0 < s 216; omega) room
      (by change bits (s 216) ≤ _; rw [tag]; exact one_fits room) (trace_skip W clientWrites s)
    refine ⟨s, path, win, ?_, fun e => nomatch e⟩
    rw [(win.payload z rfl).1, Int.toNat_natCast]
    exact (win.valid z rfl).1

theorem advance_empty (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    advance B t a c = none ↔ a = none ∧ c = none := by
  cases a <;> cases c <;> simp [advance]
  split <;> simp

theorem advance_isSome (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    (advance B t a c).isSome = (a.isSome || c.isSome) := by
  cases a <;> cases c <;> simp [advance]
  split <;> rfl

def pairTicks (m : ℕ) (a c : Reply n) :=
  1 + (2 + (stepTicks m none a + (stepTicks m a c + finishTicks (a.isSome || c.isSome))))

def pairLog (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) : Log :=
  [none] ++ ([none,none] ++ (stepLog p q d B t none a ++
    (stepLog p q (d+2) B t a c ++ finishLog (a.isSome || c.isSome))))

theorem pair_no_stores (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    stores (pairLog p q d B t a c) = [] := by
  rw [pairLog, stores_append, stores_append, stores_append, stores_append,
    step_no_stores, step_no_stores]
  cases (a.isSome || c.isSome) <;> rfl

theorem pair_counts (m : ℕ) (x z : Row n) :
    pairTicks m (none : Reply n) none = 27 ∧
    pairTicks m (some x) none = scoreTicks m n + 27 ∧
    pairTicks m none (some z) = scoreTicks m n + 27 ∧
    pairTicks m (some x) (some z) = 2*scoreTicks m n + 29 := by
  simp [pairTicks, stepTicks, fetchTicks, updateTicks, commitTicks, finishTicks]
  omega

/-- Both updates are explicit subtexts. No register, descriptor or winner
is supplied between calls. A positive result always names a scored row. -/
theorem pair_exact (h : Inputs W p q w B t s) (ds : StreamAt W w s d [a,c])
    (addr : s 222 = (d : ℤ)) (clean : a = none → c = none → ZeroRow W n s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W pairText s y (pairTicks m a c) clientWrites (pairLog p q d B t a c) ∧
      Winner W w B t (advance B t a c) y ∧
      Located W y ((y 217).toNat, Orient.combine B t (value a) (value c)) ∧
      (a = none → c = none → y 217 = s 223) := by
  have count := count_exact h.room s
  obtain ⟨u, init, empty, cur⟩ := init_exact (k := 2) (d := d) (s := s.update 221 2)
    h.room (by simp) (by simp [Finsupp.update_apply, addr])
  have setup := count.frame.trans init.frame
  obtain ⟨v, left, first, next⟩ := step_exact (h.keep setup) (Winner.empty empty)
    (ds.keep setup) cur wide
  rw [advance_none] at first
  have mid := setup.trans left.frame
  obtain ⟨z, right, second, last⟩ := step_exact (h.keep mid) first (ds.tail.keep mid) next wide
  have after := mid.trans right.frame
  have ready (e : advance B t a c = none) : ZeroRow W n z := by
    obtain ⟨ea, ec⟩ := (advance_empty B t a c).mp e
    exact (clean ea ec).keep after
  obtain ⟨y, finish, out, loc, miss⟩ := fallback_exact h.room last.one second ready
  rw [advance_combine] at loc
  rw [advance_isSome] at finish
  refine ⟨y, count.seq (init.seq (left.seq (right.seq finish))), out, loc, ?_⟩
  exact fun ea ec => (miss ((advance_empty B t a c).mpr ⟨ea, ec⟩)).trans (after 223 (by decide))

#print axioms ZeroRow.keep
#print axioms count_exact
#print axioms fallback_copy
#print axioms fallback_exact
#print axioms advance_empty
#print axioms advance_isSome
#print axioms pair_no_stores
#print axioms pair_counts
#print axioms pair_exact

end CVPRelease.ScoreFold
