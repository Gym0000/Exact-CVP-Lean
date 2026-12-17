import ExactCVP.ReleaseSparsePairsOriginal

/-! # Charged returning runs from resident lists and the original cleared instance -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

variable {H L m n u v w : ℕ} {D : Bases} {s : LinftySVP.Algorithm.Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs ys : List (Coeff n)} {h : Coeff n}

/-- A single allowance for the cleared input, the two count operands and
both signed additions. It is a proof parameter only. -/
def width (A : Basis m n) (t : Fin m → ℚ) (w u v : ℕ) :=
  ScoreRAM.wireWidth A t (pairWidth w u v)

def window (H : ℕ) (A : Basis m n) (t : Fin m → ℚ) (w u v : ℕ) :=
  ScoreRAM.window H (width A t w u v) m n

def budget (c m n : ℕ) := 64*((c+1)*(m+1)*(n+1))

/-- A polynomial in the bit lengths, including the largest jump or memory
endpoint. The iteration count is kept separate. -/
def wordLimit (H L : ℕ) (A : Basis m n) (t : Fin m → ℚ) (w u v : ℕ) :=
  11*(Spec.cvpBits A t).length + 4*(w+2+u.size+v.size) + (max H L).size + 5

def price (H L : ℕ) (A : Basis m n) (t : Fin m → ℚ) (w u v : ℕ) :=
  1 + 3*(max H L).size + (wordLimit H L A t w u v + 1)^2

theorem word_bound (H L : ℕ) (A : Basis m n) (t : Fin m → ℚ) (w u v : ℕ) :
    ScoreRAM.wordBound H L (width A t w u v) m n ≤ wordLimit H L A t w u v := by
  apply (ScoreRAM.wire_word_bound A t (pairWidth w u v) H L).trans
  unfold wordLimit pairWidth
  omega

theorem price_bound (H L : ℕ) (A : Basis m n) (t : Fin m → ℚ) (w u v : ℕ) :
    ScoreRAM.tickPrice H L (width A t w u v) m n ≤ price H L A t w u v := by
  unfold ScoreRAM.tickPrice price
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right
    (word_bound H L A t w u v) 1) 2) _

theorem list_bounds (A : Basis m n) (t : Fin m → ℚ)
    (hx : ∀ x ∈ xs, Fits w x) (hy : ∀ y ∈ ys, Fits w y) (hh : Fits w h) :
    Bounds w (width A t w xs.length ys.length) (ScoreRAM.clearedX A t) (ScoreRAM.clearedV A t)
      xs.get ys.get h := by
  obtain ⟨hm, ht⟩ := ScoreRAM.cleared_bits A t (pairWidth w xs.length ys.length)
  exact ⟨fun i => hx _ (List.get_mem ..), fun i => hy _ (List.get_mem ..), hh, hm, ht,
    le_max_right ..⟩

/-- Full execution over lists. No positivity, rank, distinctness, minimum
uniqueness or prior scratch contents occur among the hypotheses. -/
theorem list_exact (lay : Layout (window H A t w xs.length ys.length) D m n xs.length ys.length)
    (input : Resident D A t xs ys h s) (hx : ∀ x ∈ xs, Fits w x) (hy : ∀ y ∈ ys, Fits w y)
    (hh : Fits w h) :
    ∃ b, ExactRun (window H A t w xs.length ys.length) searchText s b
        (searchTicks (xs.length*ys.length) m n) (searchWrites D (xs.length*ys.length) n) ∧
      Result D A t xs ys h b := by
  obtain ⟨b, path, result⟩ := search_exact lay input (list_bounds A t hx hy hh)
    (ScoreRAM.window_fits ..)
  exact ⟨b, path, result_of_integer result⟩

theorem list_contract (lay : Layout (window H A t w xs.length ys.length) D m n xs.length ys.length)
    (input : Resident D A t xs ys h s) (hx : ∀ x ∈ xs, Fits w x) (hy : ∀ y ∈ ys, Fits w y)
    (hh : Fits w h) :
    Runs (window H A t w xs.length ys.length) searchText s (searchTicks (xs.length*ys.length) m n)
      (searchWrites D (xs.length*ys.length) n) (fun b =>
        Result D A t xs ys h b ∧ SameOutside (searchWrites D (xs.length*ys.length) n) s b) ∧
    PrefixIn searchText s (searchTicks (xs.length*ys.length) m n)
      (searchWrites D (xs.length*ys.length) n) ∧
    searchTicks (xs.length*ys.length) m n ≤ budget (xs.length*ys.length) m n := by
  obtain ⟨_, path, result⟩ := list_exact lay input hx hy hh
  exact ⟨path.runs ⟨result, path.frame⟩, path.writes, search_rate ..⟩

/-- At every prefix in every embedding, the descriptor and all five original
read regions still represent the same input. This includes arbitrary unrelated
high memory on either side of the window and in gaps between output arrays. -/
def Preserved (P : LinftySVP.Algorithm.Program) (a : LinftySVP.Algorithm.State)
    (D : Bases) (A : Basis m n) (t : Fin m → ℚ) (xs ys : List (Coeff n)) (h : Coeff n) : Prop :=
  ∀ j ≤ searchTicks (xs.length*ys.length) m n,
    ∀ b ∈ (LinftySVP.Algorithm.run P j a).support, Resident D A t xs ys h b.mem ∧
      ∀ r, 256 < r → r ∉ outputs D (xs.length*ys.length) n → b.mem r = a.mem r

/-- The physical program need only be present at the current PC. This
simultaneously gives the pure return, prefix bounds, write confinement,
PC advance, live return and a bound on the actual RAM clock. -/
theorem list_placed {P : LinftySVP.Algorithm.Program} {a : LinftySVP.Algorithm.State}
    (lay : Layout (window H A t w xs.length ys.length) D m n xs.length ys.length)
    (input : Resident D A t xs ys h a.mem) (hx : ∀ x ∈ xs, Fits w x) (hy : ∀ y ∈ ys, Fits w y)
    (hh : Fits w h) (live : a.halted = false) (code : At P a.pc (searchProgram a.pc))
    (limit : a.pc+129 ≤ L) :
    ∃ b, ScoreRAM.Returned H L (width A t w xs.length ys.length) m n P a b 129
        (searchTicks (xs.length*ys.length) m n) (budget (xs.length*ys.length) m n)
        (searchWrites D (xs.length*ys.length) n) ∧
      Result D A t xs ys h b.mem ∧ Preserved P a D A t xs ys h ∧
      b.time ≤ a.time + (xs.length*ys.length+1) *
        (64*(m+1)*(n+1)*price H L A t w xs.length ys.length) := by
  obtain ⟨_, path, result⟩ := list_exact lay input hx hy hh
  obtain ⟨b, ret, post⟩ := ScoreRAM.returned_of_path (post := Result D A t xs ys h)
    path result (search_rate ..) live code limit
  refine ⟨b, ret, post, ?_, ret.time.trans (Nat.add_le_add_left ?_ _)⟩
  · intro j hj y hy'
    have fr := ret.frame j hj y hy'
    exact ⟨input.keep lay fr, fun _ high away => high_frame fr high away⟩
  · apply (Nat.mul_le_mul_right _ (price_bound H L A t w xs.length ys.length)).trans
    exact le_of_eq (by ring)

#print axioms list_exact
#print axioms list_contract
#print axioms list_placed
#print axioms word_bound
#print axioms price_bound

end CVPRelease.SparsePairs
