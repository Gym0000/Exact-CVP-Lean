import ExactCVP.ReleaseScoreRAMOrder

/-! # Exact physical store times and endpoint spacing -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open Chunks (indirect)

variable {W : Window} {s y : Memory} {p q r out m n u w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {Z : IntTable u n}

theorem loop_tick {d c a : ℕ} {f : Fin d → Log} (len : ∀ i, (f i).length = c)
    (ha : a < c) (k : ℕ) (hk : k ≤ d) (i : Fin k) :
    (loopLog f k hk)[i.val*(c+3)+1+a]? = (f (i.rev.castLE hk))[a]? := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      rw [loopLog]
      simp only [Fin.val_zero, zero_mul, zero_add, List.singleton_append, Nat.add_comm 1 a,
        List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by rw [len]; exact ha)]
      rfl
    | succ i =>
      rw [loopLog, Fin.val_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by rw [len]; simp; omega),
        List.getElem?_append_right (by rw [len]; simp; omega)]
      rw [len]
      simp only [List.length_cons, List.length_nil]
      have index : i.succ.rev.castLE hk = i.rev.castLE (Nat.le_of_succ_le hk) := by
        apply Fin.ext
        simp [Fin.rev]
      rw [index, ← ih _ i]
      congr 1
      omega

/-- Zero-based tick of the store for ID i. Each iteration includes a
test, a full score call, four instructions starting with the store,
and a two-instruction transfer back to the test. -/
def storeTick (m n i : ℕ) := 4 + (i*(coreTicks m n+7)+1+coreTicks m n)

theorem storeTick_lt (m n : ℕ) (i : Fin u) : storeTick m n i.val < tableTicks u m n := by
  have h := Nat.mul_le_mul_right (coreTicks m n+7) i.isLt
  rw [Nat.succ_mul] at h
  unfold storeTick tableTicks
  rw [Nat.add_assoc (coreTicks m n) 4 3, show 4+3 = (7 : ℕ) from rfl]
  omega

theorem storeTick_step (m n i : ℕ) :
    storeTick m n (i+1) = storeTick m n i + coreTicks m n + 7 := by
  unfold storeTick
  rw [Nat.succ_mul]
  omega

theorem storeTick_last (m n i : ℕ) : storeTick m n i + 9 = tableTicks (i+1) m n := by
  unfold storeTick tableTicks
  ring

theorem tableLog_slot (p q r out : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (Z : IntTable u n)
    (i : Fin u) : (tableLog p q r out X v Z)[storeTick m n i.val]? =
      some (some (.write (out+i.val) (scores X v Z i))) := by
  let f := fun k : Fin u => cellLog p q r out X v Z k.rev
  have len (k : Fin u) : (f k).length = coreTicks m n + 4 := cellLog_length ..
  rw [tableLog, storeTick, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  have tick := loop_tick len (a := coreTicks m n) (by omega) u le_rfl i
  rw [Nat.add_assoc (coreTicks m n) 4 3] at tick
  rw [tick]
  have idx : (i.rev.castLE (le_refl u)).rev = i := Fin.rev_rev i
  unfold f
  rw [idx, cellLog, List.getElem?_append_right (by rw [coreLog_length]), coreLog_length,
    Nat.sub_self]
  rfl

/-- The statement is about fetched instructions of the surrounding
program, at every reachable state at the specified tick. -/
theorem table_store_at (lay : TableLayout W p q r out m n u) (h : TableInput p q r out X v Z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : FitsTable w Z)
    (wide : scoreWidth w m n ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (tableProgram a.pc)) (i : Fin u) :
    ∀ c ∈ (run P (storeTick m n i.val) a).support,
      indirect c.mem P[c.pc]? = some (.write (out+i.val) (score X v (Z i))) := by
  obtain ⟨_, tr, _⟩ := table_exact lay h hx hv hz wide
  have lt : storeTick m n i.val < (tableLog p q r out X v Z).length := by
    rw [tr.length]
    exact storeTick_lt m n i
  intro c hc
  rw [tr.accesses P a mem live code _ lt c hc]
  have slot := tableLog_slot p q r out X v Z i
  rw [List.getElem?_eq_getElem lt] at slot
  exact Option.some.inj slot

#print axioms table_store_at

end CVPRelease.ScoreRAM
