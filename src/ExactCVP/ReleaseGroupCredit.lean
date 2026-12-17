import ExactCVP.ReleaseOnlineKeys
import ExactCVP.ReleaseDebit
import ExactCVP.ReleaseDualDedup
import ExactCVP.ReleaseSmallDispatch

/-! # Testing the balance at the actual two independently deduplicated dimensions -/
namespace CVPRelease.GroupCredit
open CVP.Parameters (Schedule Cost HasRate)
open LinftySVP.Algorithm (Program State Memory addressBits)
open LinftySVP.Algorithm.Structured (fragment SameOutside)
open LinftySVP.Layered.Main (ctl lowered)
open Spec (Basis Coeff)
open Twice (Pair prepare selectPairs keepRows)
open FlagImage (Local)
open LinkRate (rank_rate const_rate scale_rate mul_zero_rate)
open OnlineLimit (debit)

variable {m n Q v k F r u j : ℕ} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ} {c : Schedule}
  {h d : Coeff n} {raw : List (Pair n)} {X : Split.IntTable u n} {ids : LabelMaterial.Pairs r u}
  {P : Program} {s z : State}

def code (target pc : ℕ) : Program :=
  fragment ctl (lowered Debit.program) pc ++ [.jmpPos 136 target]

theorem length (target pc : ℕ) : (code target pc).length = 43 := by
  rw [code,List.length_append,LinftySVP.Algorithm.Structured.fragment_length,Debit.size]
  rfl

def width (c : Schedule) (n : ℕ) := c.h.size + n + 11

def charge (c : Schedule) (target pc n : ℕ) :=
  (49 + 3*pc.size + (n + 4*width c n + pc.size + 33)^2) * (2*n + 33) +
    SmallDispatch.branchFee target 1

theorem rate (c : Schedule) (target pc : ℕ) :
    HasRate (fun n _ => charge c target pc n) 0 := by
  have k := const_rate
  have r := rank_rate
  have w := ((k c.h.size).add r).add (k 11)
  have b := ((r.add (scale_rate 4 w)).add (k pc.size)).add (k 33)
  have tick := (scale_rate 2 r).add (k 33)
  exact (mul_zero_rate ((k (49+3*pc.size)).add (SvcRate.pow_rate b 2)) tick).add
    (k (SmallDispatch.branchFee target 1))

theorem count_le {a : ℕ} (f : Pair n → Coeff a) (raw : List (Pair n)) (d : Coeff n) :
    (keepRows f (selectPairs raw d)).length ≤ raw.length := by
  rw [← List.length_map f,Twice.map_keepRows]
  exact (List.dedup_sublist _).length_le.trans
    ((List.length_map _).le.trans (List.length_filter_le ..))

theorem bound {i : ℕ} (hi : i ≤ Meter.limit c n) : i.size ≤ width c n := by
  have u := Nat.size_le_size hi
  rw [Meter.limit,Nat.pow_eq,show (512:ℕ) = 2^9 by decide,← pow_add,Nat.size_pow] at u
  unfold width;omega

def dimensions (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (raw : List (Pair n)) (d : Coeff n) :=
  let C := prepare A t t₁ t₂
  let group := selectPairs raw d
  ((keepRows (C.midRow h) group).length,(keepRows C.diffRow group).length)

theorem sizes (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n) (d : Coeff n)
    (left : v ≤ Meter.limit c n) (cost : raw.length ≤ Meter.limit c n)
    (limit : Q ≤ Meter.limit c n) :
    Debit.width c v (dimensions A t t₁ t₂ h raw d) Q ≤ width c n := by
  rw [Debit.width]
  exact max_le (max_le (by unfold width;omega) (bound left))
    (max_le (max_le (bound ((count_le _ raw d).trans cost))
      (bound ((count_le _ raw d).trans cost))) (bound limit))

structure Out (c : Schedule) (target Q amount : ℕ) (s z : State) : Prop where
  frame : SameOutside Debit.footprint s.mem z.mem
  price : z.mem 137 = (amount:ℤ)
  credit : z.mem 135 = (Debit.remaining Q amount:ℤ)
  flag : z.mem 136 = if amount ≤ Q then 1 else 0
  pc : z.pc = if amount ≤ Q then target else s.pc+43

theorem join (target : ℕ)
    (group : DualDedup.Group F (prepare A t t₁ t₂) X h ids (selectPairs raw d) s.mem)
    (rank : s.mem 132 = (n:ℤ)) (divisor : s.mem 133 = (c.h:ℤ))
    (rows : s.mem 134 = (v:ℤ)) (credit : s.mem 135 = (Q:ℤ))
    (left : v ≤ Meter.limit c n) (cost : raw.length ≤ Meter.limit c n) (limit : Q ≤ Meter.limit c n)
    (live : s.halted = false) (site : Guest.Placed P s.pc (code target s.pc)) :
    ∃ z, Local P s z (charge c target s.pc n) ∧
      Out c target Q (debit A t t₁ t₂ c h v raw d) s z := by
  let dims := dimensions A t t₁ t₂ h raw d
  let amount := debit A t t₁ t₂ c h v raw d
  have input : Debit.Input c n v dims Q s.mem :=
    ⟨rank,divisor,rows,credit,group.mid.count,group.delta.count⟩
  unfold code at site
  obtain ⟨k,a,call,_,pc,on,path,_,fr,_,_,_,_,_,_,time⟩ :=
    Debit.planted input live (Compile.placed_left site)
  have keep := Compile.placed_right site
  rw [LinftySVP.Algorithm.Structured.fragment_length,Debit.size,← pc] at keep
  have test : P[a.pc]? = some (.jmpPos 136 target) := keep 0 (by simp)
  have val : a.mem 136 = ((decide (amount ≤ Q)).toNat:ℤ) := by
    have flag : a.mem 136 = if amount ≤ Q then 1 else 0 := call.result.flag
    rw [flag]; by_cases ok : amount ≤ Q <;> simp [ok]
  have small : (decide (amount ≤ Q)).toNat.size ≤ 1 := by cases decide (amount ≤ Q) <;> decide
  obtain ⟨z,branch,mem,dest⟩ := SmallDispatch.branch 136 (by decide) val small on test
  have bound := sizes A t t₁ t₂ h d left cost limit
  have bill : a.time ≤ s.time +
      (49+3*s.pc.size+(n+4*width c n+s.pc.size+33)^2)*(2*n+33) := by
    apply time.trans
    change Debit.width c v (dims.1,dims.2) Q ≤ width c n at bound
    change _ ≤ s.time + (49+3*addressBits s.pc+(n+4*width c n+addressBits s.pc+33)^2)*(2*n+33)
    gcongr
    exact bound
  have member : a ∈ (LinftySVP.Algorithm.run P k s).support := by rw [path];simp
  have early : Local P s a ((49+3*s.pc.size+(n+4*width c n+s.pc.size+33)^2)*(2*n+33)) :=
    ⟨⟨k,Nat.le_of_add_le_add_left ((PublicCopy.live_ticks member on).trans bill),path⟩,bill,on⟩
  have eq : z.pc = if amount ≤ Q then target else s.pc+43 := by
    rw [dest,pc]
    by_cases h : amount ≤ Q <;> simp [h]
  exact ⟨z,early.join branch,mem.symm ▸ fr,mem.symm ▸ call.result.cost,mem.symm ▸ call.result.credit,
    mem.symm ▸ call.result.flag,eq⟩

#print axioms code
#print axioms length
#print axioms rate
#print axioms join
end CVPRelease.GroupCredit
