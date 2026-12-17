import ExactCVP.Base
import ExactCVP.MatchMath
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R

structure Input (u n k : ℕ) where
  q : List Bool
  e : Fin k → Bool
  a : Fin k → Fin n → Bool
  x : Fin u → Fin n → Bool

variable {u n k : ℕ}

namespace Input

variable (I : Input u n k)

def wire := B.raw I.q I.e I.a I.x
def Q := B.pack I.q
def f (i : Fin u) := B.hash I.a (I.x i)
def g (i : Fin u) := I.f i ^^^ B.mask I.e
def K := B.cost (2^k) I.f I.g
def trace := B.pairs (2^k) I.f I.g
def emitted := if I.K ≤ I.Q then I.K else 0
def result := if I.K ≤ I.Q then I.trace else []

def ep := (B.header u n k I.q).length + 1
def ap := I.ep + k
def xp := I.ap + k*n
def l := I.xp + u*n
def r := I.l + u
def h := I.r + u
def j := I.h + 2^k + 2^k + u
def out := I.j + 2^k + 2^k + u + 1

def Desc (m : Memory) :=
  B.desc m u n k I.Q I.ep I.ap I.xp I.l I.r I.h I.j I.out

def Loaded (m : Memory) :=
  I.Desc m ∧ B.Tagged m I.ep (List.ofFn I.e) ∧ B.Tagged m I.ap (B.flat I.a) ∧
  B.Tagged m I.xp (B.flat I.x)

def Answer (m : Memory) :=
  m 213 = (I.out:ℤ) ∧ m 214 = (I.K:ℤ) ∧ m 215 = (if I.K ≤ I.Q then 1 else 0) ∧
  B.PairsAt m I.out I.result

def Writes : Finset ℕ :=
  temps ∪ rg 214 2 ∪ rg 220 2 ∪ rg I.l (I.out-1-I.l) ∪ rg I.out (2*I.emitted)

theorem pack_length (xs : List Bool) : B.pack xs < 2^xs.length := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs x ih =>
    rw [B.pack, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, pow_succ]
    unfold B.pack at ih
    cases x <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem f_lt (i : Fin u) : I.f i < 2^k := by
  simpa only [f, B.hash,List.length_ofFn] using pack_length (List.ofFn fun j => B.dot (I.a j) (I.x i))

theorem g_lt (i : Fin u) : I.g i < 2^k :=
  Nat.xor_lt_two_pow (I.f_lt i) (by simpa only [B.mask,List.length_ofFn] using pack_length (List.ofFn I.e))

theorem trace_length : I.trace.length = I.K := Pilot.length_pairs _ _ _
theorem trace_nodup : I.trace.Nodup := Pilot.nodup_pairs _ _ _
theorem trace_mem (i j : Fin u) : (i,j) ∈ I.trace ↔ I.f i ^^^ I.f j = B.mask I.e :=
  Pilot.mem_pairs_xor (I.f_lt i)

theorem K_le : I.K ≤ u*u := by
  calc
    _ = (Finset.univ.filter fun p : Fin u × Fin u => I.f p.1 = I.g p.2).card :=
      Pilot.cost_eq_card_filter _ _ I.f_lt
    _ ≤ Fintype.card (Fin u × Fin u) := Finset.card_le_univ _
    _ = _ := by simp

theorem emitted_le : I.emitted ≤ u*u := by
  unfold emitted
  split
  · exact I.K_le
  · omega

theorem result_length : I.result.length = I.emitted := by
  unfold result emitted
  split
  · exact I.trace_length
  · rfl

theorem result_spec :
    I.result.Nodup ∧ I.result.length ≤ I.Q ∧
      ∀ i j, (i,j) ∈ I.result ↔ I.K ≤ I.Q ∧ I.f i ^^^ I.f j = B.mask I.e := by
  unfold result
  split
  · rename_i h
    exact ⟨I.trace_nodup,I.trace_length.trans_le h,fun i j => by simp [h,I.trace_mem]⟩
  · rename_i h
    simp [h]

theorem table_work {v : ℕ} (f : Fin v → ℕ) (C : ℕ) :
    (∑ c ∈ Finset.range C, (B.ids f c).length) ≤ v := by
  have h (c : ℕ) : (B.ids f c).length = (Finset.univ.filter fun i => f i = c).card := by
    have e : (Pilot.ids f c).toFinset = (Finset.univ.filter fun i => f i = c) := by
      ext i; simp
    rw [← e, List.toFinset_card_of_nodup (Pilot.nodup_ids ..)]
    rfl
  simp_rw [h]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin v)) (fun i => f i ∈ Finset.range C))

theorem flat_length {a b : ℕ} (x : Fin a → Fin b → Bool) :
    (B.flat x).length = a*b := by
  rw [B.flat,List.length_flatten]
  simp only [List.map_ofFn,Function.comp_def,List.length_ofFn,List.ofFn_const,List.sum_replicate,smul_eq_mul]

theorem ep_eq : I.ep = 261 + u + n + k + 2*I.q.length := by
  simp only [ep,B.header,B.unary,List.length_append,List.length_replicate,List.length_singleton]; omega

theorem low : 257 < I.ep := by rw [I.ep_eq]; omega

theorem wire_length : I.wire.length + 1 = I.l := by
  simp only [wire, B.raw, List.length_append, List.length_ofFn, flat_length, l, xp, ap, ep]
  omega

theorem desc_frame {m z : Memory} (hm : I.Desc m)
    (fr : ∀ p, 201 ≤ p → p ≤ 213 → z p = m p) : I.Desc z := by
  unfold Desc B.desc at *
  simpa only [fr 201 (by decide) (by decide),fr 202 (by decide) (by decide),
    fr 203 (by decide) (by decide),fr 204 (by decide) (by decide),fr 205 (by decide) (by decide),
    fr 206 (by decide) (by decide),fr 207 (by decide) (by decide),fr 208 (by decide) (by decide),
    fr 209 (by decide) (by decide),fr 210 (by decide) (by decide),fr 211 (by decide) (by decide),
    fr 212 (by decide) (by decide),fr 213 (by decide) (by decide)] using hm

theorem Writes_safe {p : ℕ} (hp : p ∈ I.Writes) :
    (20 ≤ p ∧ p < 200) ∨ p=256 ∨ (214 ≤ p ∧ p < 216) ∨ (220 ≤ p ∧ p < 222) ∨
      (I.l ≤ p ∧ p < I.out-1) ∨ (I.out ≤ p ∧ p < I.out+2*I.emitted) := by
  simp only [Writes, Finset.mem_union, mem_temps, mem_rg] at hp
  have lo := I.low
  unfold out j h r l xp ap at *
  omega

theorem sentinels {m z : Memory} (fr : SameOutside I.Writes m z) :
    z (I.out - 1) = m (I.out - 1) ∧
    ∀ a, I.out + 2*I.emitted ≤ a → z a = m a := by
  have lo : 257 < I.out-1 := by
    have t := I.low
    unfold out j h r l xp ap
    rw [Nat.add_sub_cancel]
    simp only [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le t (Nat.le_add_right ..)
  constructor
  · apply fr
    intro hx
    have := I.Writes_safe hx
    omega
  · intro a ha
    apply fr
    intro hx
    have := I.Writes_safe hx
    omega

end Input
end Pilot.R
