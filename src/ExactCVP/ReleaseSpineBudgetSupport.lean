import ExactCVP.ReleaseSpineBudgetCapture

/-!
# Erasure and an exact common-length support theorem

The weighted history can be erased before executing the public list
driver in any lawful monad. In particular, for a finite supplier the two
computations leave exactly the same unused bits and request log.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement joint top History Rows confidence)
open RecPlan (fair)
open ForestCost (capture Feed)

variable {p n d m a L K : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {back : List (Frame n)} {h : History} {zs : Rows n}

theorem bind_after_map {M : Type → Type} [Monad M] [LawfulMonad M]
    {α β γ : Type} (μ : M α) (f : α → β) (k : β → M γ) :
    ((f <$> μ) >>= k) = (μ >>= fun a => k (f a)) := by
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind]

/-- Erasure is exact even for effectful block suppliers. -/
theorem erase_request {M : Type → Type} [Monad M] [LawfulMonad M] (bits : RecPlan.SupplyBits M)
    (law : Agreement A t q (confidence n) back) (pos : 0 < q) (eq : 15*d+m = n) (a : ℕ) :
    Prod.snd <$> request bits eq A t q a back = ForestInput.raw A t q bits d a 4 := by
  have child := SpineLaw.plan_top bits A t pos (confidence n)
  rw [← law.records] at child
  subst n
  let n := 15*d+m
  let μ := joint bits A t (confidence n) back
  let k := root bits (rfl : 15*d+m = n) A t q a
  refine Eq.trans (b := ((top <$> μ) >>= k)) ?_ ?_
  · rw [bind_after_map,request,map_bind]
    apply bind_congr
    intro old
    rw [← bind_pure_comp Prod.snd,bind_after_map,bind_pure_comp]
    exact id_map _
  · unfold μ
    rw [child,bind_after_map,ForestArgs.raw_split,Forest.program]
    apply bind_congr
    intro xs
    exact congrArg (Forest.forest A t q bits n a (ForestInput.count n 4))
      (SpineLaw.read_erase xs)

/-- A deterministic, common-length traversal of the actual sampler. -/
def flat (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    (a : ℕ) (back : List (Frame n)) (x : Front.Bits K) : History × Rows n :=
  (request capture eq A t q a back (List.ofFn x,[])).1

theorem Original.support_range (cert : Original A t q margin d a L back)
    (eq : 15*d+m = n) (room : budget n d a * tapeUnit n L ≤ K) :
    (request fair eq A t q a back).support = Set.range (flat (K := K) eq A t q a back) := by
  ext pair
  rcases pair with ⟨old,roots⟩
  constructor
  · intro mem
    obtain ⟨tape,len,run⟩ := request_replay cert.law mem
    have le := len.trans_le ((cert.arithmetic eq mem).total.trans room)
    let tail := List.replicate (K-tape.length) false
    have size : (tape ++ tail).length = K := by
      rw [List.length_append,show tail.length = K-tape.length from List.length_replicate,
        Nat.add_sub_of_le le]
    have vector {k : ℕ} (z : List Bool) (e : z.length = k) :
        ∃ x : Front.Bits k, List.ofFn x = z := by
      subst k
      exact ⟨z.get,List.ofFn_get z⟩
    obtain ⟨x,hx⟩ := vector _ size
    exact ⟨x,by rw [flat,hx,run]⟩
  · rintro ⟨x,he⟩
    exact he ▸ (request_capture cert.law eq a (List.ofFn x) []).1

/-- Every input tape yields a supported outcome. The final equality
for a long enough tape rules out any missing bits in any block. -/
theorem Original.finite (cert : Original A t q margin d a L back)
    (eq : 15*d+m = n) (tape : List Bool) (prior : List ℕ) :
    let obs := request capture eq A t q a back (tape,prior)
    let h := obs.1.1
    let zs := obs.1.2
    let lengths := log eq A t q back h
    let bound := budget n d a * tapeUnit n L
    (zs,obs.2) = ForestInput.raw A t q capture d a 4 (tape,prior) ∧
    Ledger A t q d a back h zs ∧ Arithmetic A t q a L eq back h zs ∧
    obs.2 = (tape.drop lengths.sum,lengths ++ prior) ∧
    lengths.length = back.length ∧ lengths.sum ≤ bound ∧
    (bound ≤ tape.length → obs.2.1.length + lengths.sum = tape.length) := by
  intro obs h zs lengths bound
  obtain ⟨mem,state⟩ := request_capture cert.law eq a tape prior
  have exactRun : (zs,obs.2) = ForestInput.raw A t q capture d a 4 (tape,prior) :=
    congrFun (erase_request capture cert.law cert.positive eq a) (tape,prior)
  have arithmetic := cert.arithmetic eq mem
  have sum : lengths.sum = requestBits eq A t q back h := log_sum ..
  have paid := sum.trans_le arithmetic.total
  have rest : obs.2 = (tape.drop lengths.sum,lengths ++ prior) := by rw [sum]; exact state
  refine ⟨exactRun,cert.outcomes eq mem,arithmetic,rest,
    log_length cert.law eq ((request_iff eq).mp mem).1,paid,?_⟩
  intro enough
  rw [rest]
  exact (congrArg (· + lengths.sum) List.length_drop).trans (Nat.sub_add_cancel (paid.trans enough))

end CVPRelease.SpineBudget
