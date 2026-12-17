import ExactCVP.ReleaseSplitWalk
import ExactCVP.ReleaseGridOrder
import ExactCVP.ReleaseScoreFold

/-!
# Spending the dense block budget one group at a time

The amount needed by a group is a function of the fixed input draw.
Later replies never influence it. Earlier calls have already spent their
time if a later group is too expensive. The terminal value on that path
is a failure, regardless of every reply already received.
-/
namespace CVPRelease.OnlineLimit
variable {ι α σ β : Type}

/-- A left fold, testing each debit before requesting the next answer. -/
def loop {M : Type → Type} [Monad M] (ask : ι → M α) (cost : ι → ℕ)
    (update : σ → α → σ) (answer : σ → Option β) : List ι → ℕ → σ → M (Option β)
  | [], _, s => pure (answer s)
  | i :: is, b, s => if cost i ≤ b then
      ask i >>= fun y => loop ask cost update answer is (b-cost i) (update s y)
    else pure none

def paid (cost : ι → ℕ) : List ι → ℕ → List ι
  | [], _ => []
  | i::is, b => if cost i ≤ b then i :: paid cost is (b-cost i) else []

theorem bounded (cost : ι → ℕ) (is : List ι) (b : ℕ) :
    ((paid cost is b).map cost).sum ≤ b := by
  induction is generalizing b with
  | nil => simp [paid]
  | cons i is ih =>
    rw [paid]
    split
    · rw [List.map_cons,List.sum_cons]
      have := ih (b-cost i);omega
    · simp

theorem cut (cost : ι → ℕ) (is : List ι) (b : ℕ) :
    let xs := paid cost is b
    is = xs ∨ ∃ j js, is = xs ++ j::js ∧ b < (xs.map cost).sum + cost j := by
  induction is generalizing b with
  | nil => exact Or.inl rfl
  | cons i is ih =>
    by_cases ok : cost i ≤ b
    · simp only [paid,ite_eq_left ok]
      rcases ih (b-cost i) with a | ⟨j,js,a,h⟩
      · exact Or.inl (congrArg (List.cons i) a)
      · exact Or.inr ⟨j,js,congrArg (List.cons i) a,by rw [List.map_cons,List.sum_cons];omega⟩
    · simp only [paid,ite_eq_right ok]
      exact Or.inr ⟨i,is,rfl,by simp;omega⟩

theorem complete (cost : ι → ℕ) (is : List ι) (b : ℕ) :
    paid cost is b = is ↔ (is.map cost).sum ≤ b := by
  constructor
  · intro h; simpa only [h] using bounded cost is b
  · intro h
    rcases cut cost is b with eq | ⟨j,js,eq,no⟩
    · exact eq.symm
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h; omega

/-- This equality is an equality of returned-value distributions.
The two algorithms need not ask the same number of questions on a rejection. -/
theorem law (ask : ι → PMF α) (cost : ι → ℕ)
    (update : σ → α → σ) (answer : σ → Option β) (is : List ι) (b : ℕ) (s : σ) :
    loop ask cost update answer is b s =
      if (is.map cost).sum ≤ b then
        (Split.drawAll ask is).map (fun ys => answer (ys.foldl update s))
      else PMF.pure none := by
  induction is generalizing b s with
  | nil => simp only [loop,List.map_nil,List.sum_nil,Nat.zero_le,ite_true,
      Split.drawAll,PMF.pure_map,List.foldl_nil];rfl
  | cons i is ih =>
    rw [loop,List.map_cons,List.sum_cons]
    by_cases enough : cost i ≤ b
    · rw [ite_eq_left enough]
      by_cases ok : (is.map cost).sum ≤ b-cost i
      · rw [ite_eq_left (by omega),Split.drawAll,PMF.map_bind]
        apply congrArg (PMF.bind _)
        funext x
        rw [ih,ite_eq_left ok,PMF.map_comp]
        rfl
      · rw [ite_eq_right (by omega)]
        change PMF.bind (ask i) _ = _
        simp only [ih,ite_eq_right ok,PMF.bind_const]
    · rw [ite_eq_right enough,ite_eq_right (by omega)];rfl

open Spec (Basis Coeff)
open CVP.Parameters (Schedule block)
open CVP.Recombination (Draw)
open TileRows (rectangleCount chosen hashPairs)
open Twice (Pair selectPairs prepare)
open DenseCoeff (charge keyLaw choose)
open LinftySVP.Algorithm (Program)

variable {m n k : ℕ} (A : Basis m n) (t t₁ t₂ : Fin m → ℚ)

def improve := FirstFold.opick (CVPBase.Distance.squared A t)

theorem agrees (a b : ScoreFold.Reply n) :
    ScoreFold.value (ScoreFold.advance A t a b) =
      improve A t (ScoreFold.value a) (ScoreFold.value b) := by
  cases a <;> cases b <;> simp [ScoreFold.value,ScoreFold.advance,improve,FirstFold.opick,
    FirstFold.pick,Tiny.score_eq]
  split <;> exact ⟨_,rfl⟩

theorem update_all (ys : List (Option (Coeff n))) :
    ys.foldl (improve A t) none = choose A t ys := by
  let assign (x : Option (Coeff n)) := x.map (Prod.mk 0)
  have step (r : ScoreFold.Reply n) (xs : List (Option (Coeff n))) :
      xs.foldl (improve A t) (ScoreFold.value r) =
        ScoreFold.value ((xs.map assign).foldl (ScoreFold.advance A t) r) := by
    induction xs generalizing r with
    | nil => rfl
    | cons x xs ih =>
      have eq : ScoreFold.value (assign x) = x := by cases x <;> rfl
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,← ih,agrees,eq]
  have values : ScoreFold.replies (ys.map assign) = ys := by
    rw [ScoreFold.replies,List.map_map]
    have eq : ScoreFold.value ∘ assign = id := by funext x;cases x <;> rfl
    rw [eq,List.map_id]
  exact (step none ys).trans ((ScoreFold.best_choose A t (ys.map assign)).trans
    (congrArg (choose A t) values))

def debit (c : Schedule) (h : Coeff n) (v : ℕ) (raw : List (Pair n)) (d : Coeff n) :=
  Meter.tile c n * rectangleCount (prepare A t t₁ t₂) h v (2^block n) (selectPairs raw d)

theorem total (c : Schedule) (h : Coeff n) (xs ys : List (Coeff n)) (φ : Draw k n) :
    let raw := hashPairs φ xs
    charge c A t t₁ t₂ h xs ys φ = xs.length+ys.length+raw.length +
      ((chosen raw).map (debit A t t₁ t₂ c h ys.length raw)).sum := by
  intro raw
  have pay (ds : List (Coeff n)) :
      Meter.tile c n * ((ds.map (fun d => rectangleCount (prepare A t t₁ t₂) h ys.length
        (2^block n) (selectPairs raw d))).foldr (· + ·) 0) =
          (ds.map (debit A t t₁ t₂ c h ys.length raw)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons,List.map_cons,List.foldr_cons,Nat.mul_add,ih,List.sum_cons]; rfl
  exact congrArg (fun z => xs.length+ys.length+raw.length+z) (pay (chosen raw))

noncomputable def online (c : Schedule) (h : Coeff n) (xs ys : List (Coeff n)) (φ : Draw k n)
    (Z : Program) (T : ℕ → ℕ) :=
  let raw := hashPairs φ xs
  let fixed := xs.length+ys.length+raw.length
  if fixed ≤ Meter.limit c n then
    loop (keyLaw A t t₁ t₂ h ys Z T raw) (debit A t t₁ t₂ c h ys.length raw)
      (improve A t) id (chosen raw) (Meter.limit c n - fixed) none
  else PMF.pure none

theorem onDraw (c : Schedule) (h : Coeff n) (xs ys : List (Coeff n)) (φ : Draw k n)
    (Z : Program) (T : ℕ → ℕ) :
    online A t t₁ t₂ c h xs ys φ Z T =
      DenseCoeff.onDrawWith c A t t₁ t₂ h xs ys (DenseCoeff.interpret n Z T) φ := by
  have eq := total A t t₁ t₂ c h xs ys φ
  dsimp only at eq
  unfold online
  dsimp only
  split
  · rw [law]
    split
    · rw [DenseCoeff.onDrawWith_keep _ _ _ _ _ _ _ _ _ _ (by omega),DenseCoeff.visitWith_law,
        PMF.monad_map_eq_map]
      simp only [id_eq,update_all]
      rfl
    · rw [DenseCoeff.onDrawWith_timeout _ _ _ _ _ _ _ _ _ _ (by omega)]
      rfl
  · rw [DenseCoeff.onDrawWith_timeout _ _ _ _ _ _ _ _ _ _ (by omega)]
    rfl

#print axioms loop
#print axioms paid
#print axioms bounded
#print axioms cut
#print axioms law
#print axioms agrees
#print axioms update_all
#print axioms debit
#print axioms onDraw
end CVPRelease.OnlineLimit
