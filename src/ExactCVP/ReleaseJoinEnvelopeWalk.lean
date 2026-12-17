import ExactCVP.ReleaseJoinEnvelopeBatch

/-!
# Recovering requests from the original walk

A supported walk can be expanded into the direct replies, the fallback,
and one record per actual hot repetition. A sparse record contributes no
join request. A dense record contributes the forward request followed by
the reverse request, including when one or both return no coefficient.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost cold hot)
open LinftySVP.Algorithm (Program)
open Spec (Basis Coeff)
open GroupGate (Data)

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {c : Schedule}
  {S Z : Program} {U : Cost} {T : ℕ → ℕ} {us : List (Coeff n)}

/-- The logical arguments of one orientation and its optional answer.
Physical addresses are still chosen by the host. -/
structure Request (m n : ℕ) where
  first : Fin m → ℚ
  second : Fin m → ℚ
  shift : Coeff n
  xs : List (Coeff n)
  ys : List (Coeff n)
  reply : Option (Coeff n)

def Request.Matches (q : Request m n) (A : Basis m n) (t : Fin m → ℚ)
    (c : Schedule) (D : Data m n) : Prop :=
  D.c = c ∧ D.shift = q.shift ∧ D.xs = q.xs ∧ D.ys = q.ys ∧
    D.C = Twice.prepare A t q.first q.second

def Request.Supported (q : Request m n) (A : Basis m n) (t : Fin m → ℚ)
    (c : Schedule) (Z : Program) (T : ℕ → ℕ) : Prop :=
  q.reply ∈ (DenseCoeff.law c A t q.first q.second q.shift q.xs q.ys Z T).support

structure Trial (n : ℕ) where
  scales : ℚ × ℚ
  tag : Fin n → Bool
  xs : List (Coeff n)
  ys : List (Coeff n)
  answer : Coeff n
  forward : Option (Coeff n)
  reverse : Option (Coeff n)

namespace Trial

def left (r : Trial n) (t : Fin m → ℚ) : Request m n :=
  ⟨t,(fun _ => Tiny.zeroQ),ActualTags.bitLift r.tag,r.xs,r.ys,r.forward⟩

def right (r : Trial n) (t : Fin m → ℚ) : Request m n :=
  ⟨(fun _ => Tiny.zeroQ),t,ActualTags.bitLift r.tag,r.ys,r.xs,r.reverse⟩

def size (r : Trial n) (c : Schedule) := r.xs.length * r.ys.length * Nat.pow 2 (hot c n)

def requests (t : Fin m → ℚ) (c : Schedule) (r : Trial n) : List (Request m n) :=
  if r.size c ≤ Nat.pow 2 n then [] else [r.left t,r.right t]

structure Valid (r : Trial n) (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) : Prop where
  coldPos : r.scales.1 ∈ GridSolve.positions A (cold c n)
  hotPos : r.scales.2 ∈ GridSolve.positions A (hot c n)
  first : r.xs ∈ (Warm.make A r.scales.1 r.scales.2 us RecPlan.fair c
    (ActualTags.queries A t r.tag).1).support
  second : r.ys ∈ (Warm.make A r.scales.1 r.scales.2 us RecPlan.fair c
    (ActualTags.queries A t r.tag).2).support
  sparse : r.size c ≤ 2^n → r.answer = CleanList.choose A t
    (Orient.pairSums (ActualTags.bitLift r.tag) r.xs r.ys)
  dense : 2^n < r.size c → (r.left t).Supported A t c Z T ∧
    (r.right t).Supported A t c Z T ∧ r.answer = Orient.combine A t r.forward r.reverse

theorem Valid.request {r : Trial n} (h : r.Valid A t c us Z T)
    (path : us ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support)
    {q : Request m n} (mem : q ∈ r.requests t c) :
    q.Supported A t c Z T ∧ 0 < q.xs.length ∧ 0 < q.ys.length ∧
    ∀ D, q.Matches A t c D → WarmInput A t c S U D := by
  rw [requests] at mem
  split at mem
  · contradiction
  next large =>
    obtain ⟨leftLaw,rightLaw,_⟩ := h.dense (not_le.mp large)
    have pos := Nat.pos_of_mul_pos_right
      (show 0 < r.xs.length * r.ys.length * 2 ^ hot c n from
        (Nat.zero_le _).trans_lt (not_le.mp large))
    have x := Nat.pos_of_mul_pos_right pos
    have y := Nat.pos_of_mul_pos_left pos
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · refine ⟨leftLaw,x,y,?_⟩
      rintro D ⟨eq,shift,a,b,d⟩
      exact ⟨eq,us,path,_,h.coldPos,_,h.hotPos,_,shift,_,h.first,_,h.second,.inl ⟨a,b,d⟩⟩
    · refine ⟨rightLaw,y,x,?_⟩
      rintro D ⟨eq,shift,a,b,d⟩
      exact ⟨eq,us,path,_,h.coldPos,_,h.hotPos,_,shift,_,h.first,_,h.second,.inr ⟨a,b,d⟩⟩

end Trial

/-- Precisely the repeated ordered position pairs, with no deduplication. -/
def pairs (A : Basis m n) (c : Schedule) : List (ℚ × ℚ) :=
  (GridSolve.positions A (cold c n)).flatMap fun u =>
    (GridSolve.positions A (hot c n)).flatMap fun v =>
      List.replicate (GridSolve.blockSize c n * 4) (u,v)

noncomputable def action (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) (p : ℚ × ℚ) :=
  GridOrder.trialLaw A t c us (GridSolve.search A t c Z T) p.1 p.2

theorem map_pairs (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) :
    (pairs A c).map (action A t c us Z T) = hotTurns A t c us Z T := by
  rw [hotTurns_eq]
  simp only [pairs, List.map_flatMap, List.map_replicate, action]
  rfl

theorem pairs_length (A : Basis m n) (c : Schedule) :
    (pairs A c).length = repetitions A c := by
  have eq := congrArg List.length (map_pairs A 0 c [] [] (fun _ => 0))
  rwa [List.length_map, hotTurns_length] at eq

theorem trial_of_action {p : ℚ × ℚ} (hp : p ∈ pairs A c) {z : Coeff n}
    (hz : z ∈ (action A t c us Z T p).support) :
    ∃ r : Trial n, r.scales = p ∧ r.answer = z ∧ r.Valid A t c us Z T := by
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,rep⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp rep
  rw [action,GridOrder.trialLaw,Warm.trial] at hz
  obtain ⟨w,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  rw [Warm.atTag] at hz
  obtain ⟨xs,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨ys,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  change z ∈ (Orient.law c A t w xs ys Z T).support at hz
  rcases le_or_gt (xs.length * ys.length * 2 ^ hot c n) (2 ^ n) with small | large
  · rw [Orient.law_sparse small, PMF.mem_support_pure_iff] at hz
    exact ⟨⟨(u,v),w,xs,ys,z,none,none⟩,rfl,rfl,hu,hv,hx,hy,fun _ => hz,
      fun bad => False.elim (Nat.not_lt_of_ge small bad)⟩
  · rw [Orient.law_dense large, PMF.mem_support_map_iff] at hz
    obtain ⟨ab,hab,eq⟩ := hz
    rw [Truncate.pairLaw,PMF.mem_support_bind_iff] at hab
    obtain ⟨a,ha,hmap⟩ := hab
    obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp hmap
    exact ⟨⟨(u,v),w,xs,ys,z,a,b⟩,rfl,rfl,hu,hv,hx,hy,
      fun bad => False.elim (Nat.not_le.mpr large bad),fun _ => ⟨ha,hb,eq.symm⟩⟩

end CVPRelease.JoinEnvelope
