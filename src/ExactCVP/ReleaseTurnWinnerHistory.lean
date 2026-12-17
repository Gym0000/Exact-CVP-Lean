import ExactCVP.ReleaseTurnWinnerPhysical

/-!
# Chronological occurrence and value invariants

The list of addresses is a proof index. The implementation retains only
the three cache registers and the current clean frontier.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory Program State bits)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open ScoreFold (Reply Row advance value)
open CVPBase.Distance (squared key)
open FirstFold (firstMin)
open GroupWinner (Resident)

variable {m n F G w w' p q d L : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {xs : List (Row n)} {z : Row n} {v a : Memory} {P : Program} {s : State}

/-- Score a physical occurrence in the original metric, ignoring its address. -/
def metric (B : Basis m n) (t : Fin m → ℚ) (z : Row n) := squared B t z.2

def earliest (B : Basis m n) (t : Fin m → ℚ) (xs : List (Row n)) : Reply n :=
  firstMin (metric B t) xs

theorem earliest_snoc (B : Basis m n) (t : Fin m → ℚ) (xs : List (Row n)) (z : Row n) :
    earliest B t (xs ++ [z]) = advance B t (earliest B t xs) (some z) := by
  unfold earliest
  rw [FirstFold.firstMin_append]
  cases firstMin (metric B t) xs with
  | none => rfl
  | some x =>
    simp [FirstFold.pick,metric,advance,Tiny.score_eq]
    by_cases h : squared B t z.2 < squared B t x.2 <;> simp [h]

theorem earliest_value (B : Basis m n) (t : Fin m → ℚ) (xs : List (Row n)) :
    value (earliest B t xs) = firstMin (squared B t) (xs.map Prod.snd) := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs z ih =>
    rw [earliest_snoc,OnlineLimit.agrees,ih,List.map_append,FirstFold.firstMin_append]
    rfl

/-- The online left fold and the ordered chooser agree on all lists,
including the empty prefix before any trial. -/
theorem improve_fold (B : Basis m n) (t : Fin m → ℚ) (ys : List (Coeff n)) :
    ys.foldl (fun a y => OnlineLimit.improve B t a (some y)) none =
      firstMin (squared B t) ys := by
  induction ys using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    rw [List.foldl_append,ih,FirstFold.firstMin_append]
    rfl

structure History (F w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (xs : List (Row n))
    (v : Memory) : Prop where
  cache : Incumbent F w B t (earliest B t xs) v
  frontier : xs ≠ [] → v 212 = (F : ℤ)

theorem Initialized.history (h : Initialized v a) : History F w B t [] a :=
  ⟨Incumbent.empty h.2.1 h.2.2.1 h.2.2.2,fun ne => (ne rfl).elim⟩

theorem Post.snoc (out : Post F w p q B t (earliest B t xs) z v a) :
    History F w B t (xs ++ [z]) a :=
  ⟨by rw [earliest_snoc]; exact out.cache,fun _ => out.frontier⟩

theorem History.invariant (h : History F w B t xs v) :
    Invariant F w B t (firstMin (squared B t) (xs.map Prod.snd)) v :=
  ⟨_,h.cache,earliest_value ..⟩

theorem History.choose (h : History F w B t xs v) (ne : xs ≠ []) :
    Invariant F w B t (some (CleanList.choose B t (xs.map Prod.snd))) v := by
  have inv := h.invariant
  rw [GridOrder.choose_eq]
  cases eq : firstMin (squared B t) (xs.map Prod.snd) with
  | none => exact (ne (List.map_eq_nil_iff.mp ((FirstFold.firstMin_eq_none_iff ..).mp eq))).elim
  | some y => rw [eq] at inv; exact inv

/-- The actual winner is the first minimizing occurrence, even for distinct
pointers with identical stored rows. -/
theorem History.first_index (h : History F w B t xs v) (ne : xs ≠ []) :
    ∃ (i : ℕ) (hi : i < xs.length),
      read n v = some xs[i] ∧ v 169 = 1 ∧ v 170 = (xs[i].1 : ℤ) ∧
      v 171 = key B t xs[i].2 ∧ Resident F w v xs[i] ∧
      (∀ (j : ℕ) (hj : j < xs.length), squared B t xs[i].2 ≤ squared B t xs[j].2) ∧
      (∀ (j : ℕ) (hj : j < i), squared B t xs[i].2 <
        squared B t (xs[j]'(hj.trans hi)).2) := by
  have inc := h.cache
  cases eq : earliest B t xs with
  | none => exact (ne ((FirstFold.firstMin_eq_none_iff (metric B t) xs).mp eq)).elim
  | some r =>
    obtain ⟨i,hi,atI,low,before⟩ :=
      (FirstFold.firstMin_eq_some_iff_getElem (metric B t) xs r).mp eq
    rw [eq,← atI] at inc
    exact ⟨i,hi,inc.read_eq,inc.tag,inc.ptr,inc.val,inc.row _ rfl,atI.symm ▸ low,atI.symm ▸ before⟩

/-- Sufficient recovery conditions on the intervening trial. Only the
live triple and earlier high data are used to restart the score call. -/
structure Recovery (F G : ℕ) (v a : Memory) : Prop where
  larger : F ≤ G
  tag : a 169 = v 169
  ptr : a 170 = v 170
  val : a 171 = v 171
  same : ∀ i, 265 ≤ i → i < F → a i = v i

theorem History.recover (h : History F w B t xs v) (r : Recovery F G v a) (wider : w ≤ w') :
    Incumbent G w' B t (earliest B t xs) a :=
  h.cache.keep r.larger wider r.same r.tag r.ptr r.val

theorem History.visit (h : History F w B t xs v) (r : Recovery F G v s.mem)
    (wider : w ≤ w') (arg : Args G w' p q B t z s.mem) (save : bits (s.mem 220) ≤ d)
    (live : s.halted = false) (here : At P s.pc (code s.pc)) (limit : s.pc+63 ≤ L) :
    ∃ b, Paid G L w' d m n P s b (ticks m (earliest B t xs) z)
      (accesses p q B t (earliest B t xs) z) ∧
      FlagImage.Local P s b (fee G L w' d m n) ∧
      Post G w' p q B t (earliest B t xs) z s.mem b.mem ∧
      History G w' B t (xs ++ [z]) b.mem := by
  obtain ⟨b,paid,mv,out⟩ := placed arg (h.recover r wider) save live here limit
  exact ⟨b,paid,mv,out,out.snoc⟩

#print axioms earliest_snoc
#print axioms earliest_value
#print axioms improve_fold
#print axioms Initialized.history
#print axioms History.choose
#print axioms History.first_index
#print axioms History.visit

end CVPRelease.TurnWinner
