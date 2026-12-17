import ExactCVP.ReleaseWindowTableScalar

/-! # Physical entry contract and all-prefix protection -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

variable {W : Window} {v u : Memory} {a c f m n k n₀ w e Y B : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {xs : List (Coeff (n-k))}
    {A : Basis m n} {t : Fin m → ℚ} {Q : ℚ}

/-- Both inputs, every earlier high address and everything past the new
frontier are protected. This predicate is stable throughout the call. -/
structure Preserved (a c f : ℕ) (X : Data m n) (y : Column m) (k : ℕ)
    (xs : List (Coeff (n-k))) (v u : Memory) : Prop where
  original : GramRAM.Packed u a X y
  children : Edge.TableAt u c xs.get
  earlier : ∀ j, 256 < j → j < f → u j = v j
  later : ∀ j, next f m n k xs.length ≤ j → u j = v j

theorem preserved (l : Layout a c f m n k xs.length) (input : Input a c f X y D k xs n₀ v)
    (fr : SameOutside (writes f m n k xs.length) v u) :
    Preserved a c f X y k xs v u := by
  have ha := l.colsHigh
  have hc := l.childHigh
  have old := l.colsEnd
  have rows := l.childEnd
  have hf := l.high
  have keep (j : ℕ) (lo : 256 < j) (hi : j < f) : u j = v j :=
    fr j (by rw [mem_writes]; omega)
  refine ⟨?_, ?_, keep, ?_⟩
  · intro j hj i
    have off := Nat.mul_le_mul_right m hj
    rw [Nat.succ_mul] at old
    exact (keep _ (by omega) (by omega)).trans (input.cut.xs j hj i)
  · intro i j
    have := Edge.flat_bound i j
    exact (keep _ (by omega) (by omega)).trans (input.children i j)
  · intro j hj
    exact fr _ (by
      rw [mem_writes]
      unfold next scoreBase rowBase targetBase base at hj ⊢
      omega)

/-- The genuine consumer entry, including the two reduced fields computed
from the input words. The squared score denominator is left to WeightJoin. -/
structure Ready (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (Q : ℚ) (n₀ B : ℕ) (u : Memory) : Prop where
  entry : ScaledWeights.Input (base f m n) X y D k xs Q (precision xs.length n₀) u
  cursor : u 239 = ↑(next f m n k xs.length)
  varianceBound : ScalarBounds.ratBits Q ≤ B

theorem Arrays.finish (out : Arrays f X y D k xs v) (hf : 257 < f)
    (fr : SameOutside scalarWrites v u) (prec : u 235 = ↑(precision xs.length n₀))
    (num : u 217 = Q.num) (den : u 218 = ↑Q.den) (small : ScalarBounds.ratBits Q ≤ B) :
    Ready f X y D k xs Q n₀ B u := by
  have hi : 258 ≤ base f m n := base_high hf
  have keep (j : ℕ) (hj : 256 < j) : u j = v j := fr _ (by rw [mem_scalar]; omega)
  refine ⟨⟨⟨(fr 230 (by rw [mem_scalar]; omega)).trans out.dim,
    (fr 231 (by rw [mem_scalar]; omega)).trans out.stride,
    (fr 232 (by rw [mem_scalar]; omega)).trans out.ptr,
    (fr 233 (by rw [mem_scalar]; omega)).trans out.count,
    (fr 234 (by rw [mem_scalar]; omega)).trans out.multiplier,
    prec, num, den⟩, ?_, ?_, ?_⟩, (fr 239 (by rw [mem_scalar]; omega)).trans out.cursor, small⟩
  · exact fun i j => (keep _ (by omega)).trans (out.mat i j)
  · exact fun i => (keep _ (by unfold targetBase; omega)).trans (out.target i)
  · exact fun i j => (keep _ (by unfold rowBase targetBase; omega)).trans (out.rows i j)

/-- Arbitrary caller window. The only input size bounds are for original data.
Neither the table length nor the precision rank needs to fit as an address. -/
theorem runs (l : Layout a c f m n k xs.length) (input : Input a c f X y D k xs n₀ v)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (fit : Edge.FitsTable Y xs.get)
    (raw : rawBits v ≤ B) (hn : n ≤ W.hi) (top : next f m n k xs.length ≤ W.hi)
    (wide : width m n n₀ xs.length.size w e Y B ≤ W.width) :
    Runs W text v (ticks m n k xs.length B) (writes f m n k xs.length)
      (Ready f X y D k xs (variance v) n₀ B) := by
  unfold width at wide
  have room := (l.gram hn top).room
  obtain ⟨b, path, arr, zero⟩ := arrays_exact l input hk ind small hn top (by omega)
    (hd.trans (by omega)) (by omega) (fun i j => (fit i j).trans (by omega))
  have keep := array_keep l.high path.frame
  unfold rawBits at raw
  have call := scalar_run (B := B) room zero arr.count
    ((keep 245 (by omega)).trans input.rank) (keep 56 (by omega)) (keep 57 (by omega))
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u,j,steps,cap,⟨prec,num,den,bd⟩,fr,pre⟩ := call
  have last : Edge.ExactRun W scalarText b u j scalarWrites := ⟨steps, fr, pre⟩
  have sub : scalarWrites ⊆ writes f m n k xs.length := by
    intro i hi
    rw [mem_scalar] at hi
    rw [mem_writes]
    omega
  have all := (path.enlarge (array_sub ..)).seq (last.enlarge sub)
  exact ⟨u, _, all.steps, Nat.add_le_add_left cap _, arr.finish l.high fr prec num den bd,
    all.frame, all.writes⟩

/-- The analysis window is a function solely of the resident operands. -/
def inputWindow (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (n₀ : ℕ) (v : Memory) :=
  window f m n k xs.length n₀ (ScaledWeights.basisBits X y) (bits D)
    (WeightJoin.tableBits xs.get) (rawBits v)

theorem of_input (l : Layout a c f m n k xs.length) (input : Input a c f X y D k xs n₀ v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    Runs (inputWindow f X y D k xs n₀ v) text v (ticks m n k xs.length (rawBits v))
      (writes f m n k xs.length) (Ready f X y D k xs (variance v) n₀ (rawBits v)) :=
  runs l input hk (rep.independent full) (ScaledWeights.basis_small X y) le_rfl
    (WeightJoin.table_bound _ le_rfl) le_rfl (Nat.le_add_left ..) (Nat.le_add_right ..) le_rfl

#print axioms preserved
#print axioms Arrays.finish
#print axioms runs
#print axioms of_input

end CVPRelease.WindowTable
