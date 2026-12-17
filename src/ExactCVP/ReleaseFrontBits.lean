import ExactCVP.ReleaseFrontTrial

/-!
# Exact finite uniform encodings

The decoder reads the high block first. The remaining low block provides
a fresh seed even after fixing the matrix, the routing digit, or the head
of an independent list. All arithmetic in the decoder uses natural numbers.
-/

namespace CVPRelease.Front

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream GDD.Prob
open scoped ENNReal

variable {a b : ℕ} {α β : Type*}

/-- Read the last a bits and the preceding b bits. Both blocks may be empty. -/
def cut (a b : ℕ) (x : Bits (b+a)) : Bits a × Bits b :=
  (fun i => x (Fin.natAdd b i), fun i => x (Fin.castAdd a i))

theorem cut_bijective (a b : ℕ) : Function.Bijective (cut a b) := by
  constructor
  · intro x y eq
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun (congrArg Prod.snd eq) j
    · exact congrFun (congrArg Prod.fst eq) j
  · rintro ⟨x, y⟩
    exact ⟨Fin.append y x, Prod.ext (funext (Fin.append_right y x)) (funext (Fin.append_left y x))⟩

theorem uniform_map {ι γ : Type*} [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ]
    (f : ι → γ) (hf : Function.Bijective f) :
    (Poisson.uniform ι).map f = Poisson.uniform γ := by
  ext y
  obtain ⟨x, rfl⟩ := hf.surjective y
  rw [map_apply_of_injective _ hf.injective]
  simp only [Poisson.uniform, PMF.ofFintype_apply, Fintype.card_congr (Equiv.ofBijective f hf)]

theorem uniform_pair {ι γ : Type*} [Fintype ι] [Nonempty ι] [Fintype γ] [Nonempty γ] :
    Poisson.uniform (ι × γ) = Poisson.tagged ι (Poisson.uniform γ) := by
  ext ⟨x, y⟩
  rw [Poisson.tagged_apply]
  simp only [Poisson.uniform, PMF.ofFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- The second decoder may depend on the value produced by the first. -/
theorem map_cut (f : Bits a → α) (g : α → Bits b → β) :
    (Poisson.uniform (Bits (b+a))).map (fun x => g (f (cut a b x).1) (cut a b x).2) =
      ((Poisson.uniform (Bits a)).map f).bind fun i => (Poisson.uniform (Bits b)).map (g i) := by
  let h : Bits a × Bits b → β := fun p => g (f p.1) p.2
  change (Poisson.uniform _).map (h ∘ cut a b) = _
  rw [← PMF.map_comp, uniform_map _ (cut_bijective ..), uniform_pair, Poisson.tagged,
    PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp]
  rfl

/-- Row-major position of a matrix entry. -/
def position {r c : ℕ} (i : Fin r) (j : Fin c) : Fin (r*c) :=
  ⟨j.val + c*i.val, by
    rw [Nat.add_comm, Nat.mul_comm c]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      ((Nat.succ_mul i.val c) ▸ Nat.mul_le_mul_right c i.isLt)⟩

def bit (x : Bool) : Fin 2 :=
  bif x then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩

theorem bit_bijective : Function.Bijective bit := finTwoEquiv.symm.bijective

/-- A shear uses one bit per entry, with no rank rejection. -/
def readMatrix (r c : ℕ) (x : Bits (r*c)) : Maps r c :=
  fun i j => bit (x (position i j))

theorem readMatrix_bijective (r c : ℕ) : Function.Bijective (readMatrix r c) := by
  constructor
  · intro x y eq
    funext j
    obtain ⟨⟨u, v⟩, rfl⟩ := (finProdFinEquiv (m:=r) (n:=c)).surjective j
    exact bit_bijective.injective (congrArg (fun M => M u v) eq)
  · intro M
    refine ⟨fun i => finTwoEquiv (M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2), ?_⟩
    ext i j
    change finTwoEquiv.symm (finTwoEquiv (M (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2)) = M i j
    rw [Equiv.symm_apply_apply]
    exact finTwoEquiv.symm_apply_apply _

theorem matrix_uniform (r c : ℕ) :
    (Poisson.uniform (Bits (r*c))).map (readMatrix r c) = Poisson.uniform (Maps r c) :=
  uniform_map _ (readMatrix_bijective ..)

theorem matrix_card (r c : ℕ) : Fintype.card (Maps r c) = 2^(r*c) := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (readMatrix_bijective r c))]
  simp [Bits]

/-- Little-endian binary group number. -/
def number : (p : ℕ) → Bits p → Fin (Nat.pow 2 p)
  | 0, _ => ⟨0, Nat.zero_lt_succ _⟩
  | p+1, x => position (number p (fun i => x i.succ)) (bit (x ⟨0, Nat.zero_lt_succ p⟩))

theorem number_bijective (p : ℕ) : Function.Bijective (number p) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Bits, Nat.pow_eq]⟩
  induction p with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ p ih =>
    intro x y h
    have eq := (finProdFinEquiv (m:=Nat.pow 2 p) (n:=2)).injective
      (a₁:=(number p (fun i => x i.succ), bit (x 0)))
      (a₂:=(number p (fun i => y i.succ), bit (y 0))) h
    funext i
    exact Fin.cases (bit_bijective.injective (congrArg Prod.snd eq))
      (congrFun (ih (congrArg Prod.fst eq))) i

/-- A group and its independent side bit. -/
def readDigit (p : ℕ) (x : Bits (p+1)) : Digit (Nat.pow 2 p) :=
  (number p (cut 1 p x).2, (cut 1 p x).1 ⟨0, Nat.zero_lt_succ 0⟩)

theorem digit_bijective (p : ℕ) : Function.Bijective (readDigit p) := by
  have pair : Function.Bijective (fun z : Bits 1 × Bits p => (number p z.2, z.1 0)) := by
    constructor
    · intro x y h
      refine Prod.ext (funext fun i => ?_) ((number_bijective p).injective (congrArg Prod.fst h))
      rw [Subsingleton.elim i 0]
      exact congrArg Prod.snd h
    · rintro ⟨i, j⟩
      obtain ⟨x, rfl⟩ := (number_bijective p).surjective i
      exact ⟨(fun _ => j, x), rfl⟩
  exact pair.comp (cut_bijective 1 p)

theorem digit_uniform (p : ℕ) :
    (Poisson.uniform (Bits (p+1))).map (readDigit p) = Poisson.uniform (Digit (2^p)) :=
  uniform_map (γ:=Digit (2^p)) _ (digit_bijective p)

end CVPRelease.Front
