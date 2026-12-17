import ExactCVP.ReleaseTurnWinnerHistory

/-!
# Accounting along an arbitrary realized sequence of visits

The caller accounts separately for the time between two invocations.
Frontiers can grow up to G. The clock invariant charges exactly one
extra tick for the first installation, regardless of later ties.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Program State bits WellFormed)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis)
open ScoreFold (Row)
open ScoreRAM (tickPrice wordBound)
open FlagImage (Local)

variable {m n w d F E G L start other extra u R A : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {xs : List (Row n)} {z : Row n} {P : Program} {s a : State} {U : Tiny.Change n}

/-- Number of instructions spent in the updates alone. -/
def scanTicks (m n k : ℕ) := k * (m*(10*n+17)+29) + if k = 0 then 0 else 1

theorem scanTicks_snoc (B : Basis m n) (t : Fin m → ℚ) (xs : List (Row n)) (z : Row n) :
    scanTicks m n (xs ++ [z]).length =
      scanTicks m n xs.length + ticks m (earliest B t xs) z := by
  rw [List.length_append,List.length_singleton,scanTicks,scanTicks,Nat.succ_mul,
    ite_eq_right (Nat.succ_ne_zero _)]
  cases eq : earliest B t xs with
  | none =>
    have empty := (FirstFold.firstMin_eq_none_iff (metric B t) xs).mp eq
    rw [ticks_empty,empty,List.length_nil,ite_eq_left rfl]; omega
  | some x =>
    have ne : xs.length ≠ 0 := by
      intro h
      rw [List.length_eq_zero_iff.mp h] at eq
      contradiction
    rw [ticks_present,ite_eq_right ne]; omega

def scanFee (G L w d m n k : ℕ) :=
  tickPrice G L (max w d) m n * scanTicks m n k

theorem scanFee_le (G L w d m n k : ℕ) :
    scanFee G L w d m n k ≤ k * fee G L w d m n := by
  unfold scanFee fee
  rw [Nat.mul_left_comm k]
  apply Nat.mul_le_mul_left
  unfold scanTicks
  rw [show m*(10*n+17)+30 = m*(10*n+17)+29+1 by omega,Nat.mul_add k (m*(10*n+17)+29) 1,Nat.mul_one]
  split <;> omega

theorem scanFee_polynomial (G L w d m n k : ℕ) :
    scanFee G L w d m n k ≤ k * (600 * (m+n+w+d+(max G L).size+2)^4) :=
  (scanFee_le ..).trans (Nat.mul_le_mul_left _ (fee_polynomial ..))

theorem price_mono (le : E ≤ G) :
    tickPrice E L w m n ≤ tickPrice G L w m n := by
  have addr := Nat.size_le_size (max_le_max le (le_refl L))
  unfold tickPrice wordBound
  gcongr

/-- The list and accumulated external credit are proof parameters.
No running clock or visit count needs to occupy a RAM register. -/
structure Account (start other G L w d F : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (xs : List (Row n)) (s : State) : Prop where
  history : History F w B t xs s.mem
  live : s.halted = false
  bound : F ≤ G
  time : s.time ≤ start + 27 + other + scanFee G L w d m n xs.length

theorem begin_scan (B : Basis m n) (t : Fin m → ℚ) (L w d : ℕ) (bound : F ≤ G)
    (live : s.halted = false) (here : At P s.pc (initCode s.pc)) :
    ∃ b, Local P s b 27 ∧ b.pc = s.pc+3 ∧ Initialized s.mem b.mem ∧
      Account s.time 0 G L w d F B t [] b := by
  obtain ⟨b,paid,mv,time,out⟩ := prologue live here
  exact ⟨b,mv,paid.next,out,out.history,mv.live,bound,by rw [time]; omega⟩

/-- The caller supplies the actual post-trial memory and the cost of
getting there. No determinism of that part of the computation is required. -/
theorem Account.visit {p q : ℕ} (prev : Account start other G L w d F B t xs s)
    (r : Recovery F E s.mem a.mem) (budget : a.time ≤ s.time + extra)
    (arg : Args E w p q B t z a.mem) (save : bits (a.mem 220) ≤ d) (bound : E ≤ G)
    (live : a.halted = false) (here : At P a.pc (code a.pc)) (limit : a.pc+63 ≤ L) :
    ∃ b, Paid E L w d m n P a b (ticks m (earliest B t xs) z)
        (accesses p q B t (earliest B t xs) z) ∧
      Local P a b (fee E L w d m n) ∧
      Post E w p q B t (earliest B t xs) z a.mem b.mem ∧
      Account start (other+extra) G L w d E B t (xs ++ [z]) b := by
  obtain ⟨b,paid,mv,out,next⟩ := prev.history.visit r le_rfl arg save live here limit
  refine ⟨b,paid,mv,out,next,mv.live,bound,?_⟩
  have charge := paid.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (price_mono bound)) a.time)
  have spent := prev.time
  unfold scanFee at spent ⊢
  rw [scanTicks_snoc B t,Nat.mul_add]
  omega

theorem Account.finish (acc : Account start other G L w d F B t xs s) (ne : xs ≠ [])
    (changeData : ChangeAt R F u U s.mem) (width : F.size ≤ A)
    (well : WellFormed s) (here : At P s.pc (finishCode s.pc)) :
    ∃ b, Local P s b (finishFee A) ∧ b.pc = s.pc+2 ∧ Sent s.mem b.mem ∧
      SearchFork.Output R A U (CleanList.choose B t (xs.map Prod.snd)) b ∧
      b.time ≤ start + 27 + other + scanFee G L w d m n xs.length + finishFee A := by
  obtain ⟨b,mv,pc,sent,_,_,out⟩ := TurnWinner.finish (acc.history.choose ne)
    (acc.history.frontier ne) changeData width well acc.live here
  exact ⟨b,mv,pc,sent,out,mv.time.trans (Nat.add_le_add_right acc.time _)⟩

#print axioms scanTicks_snoc
#print axioms scanFee_le
#print axioms scanFee_polynomial
#print axioms begin_scan
#print axioms Account.visit
#print axioms Account.finish

end CVPRelease.TurnWinner
