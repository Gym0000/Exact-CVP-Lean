import ExactCVP.ReleaseWarm

/-!
# Comparing arbitrary stochastic candidates and repeating a fresh action

The grid can be tested without identifying which grid position carries
the mathematical guarantee.  Every candidate is an integer coefficient
tuple even on a failed probability branch.
-/

namespace CVPRelease.Compete

open CVP CVP.ListCard CVP.IntegerAveraging CVP.Parameters GDD.Prob
variable {p n : ℕ} (A : Spec.Basis p n) (t : Fin p → ℚ)
    {M : Type → Type} [Monad M] {α : Type}

/-- The second action runs even if the first one hit a minimizer. -/
def merge (x y : M (Vec n)) : M (Vec n) :=
  x >>= fun a => (fun b => CleanList.choose A t [a,b]) <$> y

def scan (f : α → M (Vec n)) : List α → M (Vec n)
  | [] => pure (fun _ => 0)
  | x :: xs => merge A t (f x) (scan f xs)

def draws (μ : M α) : ℕ → M (List α)
  | 0 => pure []
  | k+1 => μ >>= fun x => List.cons x <$> draws μ k

def boost (μ : M (Vec n)) (B : ℕ) : M (Vec n) :=
  CleanList.choose A t <$> draws μ (B*4)

noncomputable section

def quality (μ : PMF (Vec n)) := eventProb μ {z | Spec.Nearest A t z}

theorem comparison (x y : PMF (Vec n)) :
    quality A t x ≤ quality A t (merge A t x y) ∧
    quality A t y ≤ quality A t (merge A t x y) := by
  let μ := Cold.extend x (fun _ => y)
  let f := fun z : Vec n × Vec n => CleanList.choose A t [z.1,z.2]
  have left : μ.map Prod.fst = x := Cold.extend_fst _ _
  have right : μ.map Prod.snd = y := by
    simp only [μ, Cold.extend, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id _
  have out : μ.map f = merge A t x y := by
    simp only [μ, Cold.extend, PMF.map_bind, PMF.map_comp, merge, PMF.monad_map_eq_map]
    rfl
  rw [← out]
  unfold quality
  rw [eventProb_map]
  constructor
  · rw [← left, eventProb_map]
    exact eventProb_mono _ fun z h => (CleanList.choose_correct A t
      ⟨z.1, List.mem_cons_self, h⟩).1
  · rw [← right, eventProb_map]
    exact eventProb_mono _ fun z h => (CleanList.choose_correct A t
      ⟨z.2, List.mem_cons_of_mem _ List.mem_cons_self, h⟩).1

theorem included (f : α → PMF (Vec n)) {xs : List α} {i : α} (hi : i ∈ xs) :
    quality A t (f i) ≤ quality A t (scan A t f xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [scan]
    obtain ⟨l,r⟩ := comparison A t (f x) (scan A t f xs)
    rcases List.mem_cons.mp hi with rfl | h
    · exact l
    · exact (ih h).trans r

theorem independent (μ : PMF α) (k : ℕ) : draws μ k = iidList μ k := by
  induction k with
  | zero => rw [draws,iidList_zero]; rfl
  | succ k ih => rw [draws,iidList_succ,ih]; rfl

theorem amplified (μ : PMF (Vec n)) {B : ℕ} (h : 1 ≤ (B:ℝ) * quality A t μ) :
    15/16 ≤ quality A t (boost A t μ B) := by
  have miss := Moves.iid_miss_le μ {z | Spec.Nearest A t z} h 4
  rw [quality,boost,PMF.monad_map_eq_map,independent,eventProb_map]
  have loss := (eventProb_mono (iidList μ (B*4))
    (E := (CleanList.choose A t ⁻¹' {z | Spec.Nearest A t z})ᶜ) (by
      intro xs bad z hz hit
      exact bad (CleanList.choose_correct A t ⟨z,hz,hit⟩).1)).trans miss
  rw [eventProb_compl] at loss
  linarith

end
end CVPRelease.Compete
