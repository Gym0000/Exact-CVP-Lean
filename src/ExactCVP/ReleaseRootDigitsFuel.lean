import ExactCVP.ReleaseRootDigitsLayer

/-!
# Using the coefficient bound at the returning list caller

Replace the scan of the raw table and its count by independent bounds.
The other input fields, the control addresses, the move table, and the
unnormalized scalar ports stay as supplied. The scalar price still uses
only the bit length of the correction cap. Workspace additionally uses
the cap itself, just as in FuelRate.
-/

namespace CVPRelease.RootDigits

open CVP.Parameters
open Spec (Basis Coeff)
open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open FuelRate (Call correctionCap)
open FinishRate (rowWidth)

variable {m l n d r a b R N U W V Y : ℕ} {t : Fin m → ℚ} {Q : ℚ}
    {c : Call} {P : Program} {s : State}

/-- An upper bound on the number of ordered occurrences, before filtering. -/
def rootCount (n d a R : ℕ) : ℕ := R * Nat.pow 2 (a+19*d+4*Regime.pad n)

theorem rootCount_eq (n d a R : ℕ) :
    rootCount n d a R = R * 2^(a+19*d+4*padding n) := by
  rw [rootCount, Nat.pow_eq, Regime.pad_eq]

theorem count_size (n d a R : ℕ) :
    (rootCount n d a R).size ≤ R.size + a + 19*d + 4*n := by
  rw [Nat.size_le, rootCount, Nat.pow_eq]
  have h : R < 2^R.size := Nat.size_le.mp le_rfl
  refine (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 2^(a+19*d+4*Regime.pad n))).trans_le ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := RecursiveWidth.pad_le n
  omega

/-- Evaluated without looking at the raw table. -/
def otherBits (c : Call) : ℕ := FuelRate.inputBits {c with raw := []}

/-- Only N and U supply information about the raw table. -/
def fuelBits (c : Call) (N U : ℕ) : ℕ := otherBits c + U + Moves.bits N

def fuelCost (c : Call) (N U : ℕ) : ℕ :=
  FinishRate.count N c.K (correctionCap c) * FuelRate.unit (fuelBits c N U)

theorem replace_raw (c : Call) (ys : List (Coeff c.n)) (N U : ℕ) :
    let c' := {c with raw := ys}
    fuelBits c' N U = fuelBits c N U ∧ fuelCost c' N U = fuelCost c N U :=
  ⟨rfl, rfl⟩

/-- Exact decomposition of the caller's measured input width. -/
theorem input_eq (c : Call) :
    FuelRate.inputBits c = otherBits c + rowWidth c.raw + c.R.size := by
  have empty : rowWidth ([] : List (Coeff c.n)) = 0 := rfl
  simp only [otherBits, FuelRate.inputBits, FuelRate.Call.R, FuelRate.Call.K,
    correctionCap, empty, Moves.bits_eq, List.length_nil, Nat.size_zero]
  omega

/-- The caller's final list contains corrected rows. The cap's binary
length is the only extra displacement allowance needed here. -/
def resultBits (c : Call) (U : ℕ) : ℕ :=
  max U (rowWidth c.us) + Moves.bits (correctionCap c) + 1

structure Priced (c : Call) (N U : ℕ) : Prop where
  count : c.R ≤ N
  roots : Rows U c.raw
  input : FuelRate.inputBits c ≤ fuelBits c N U
  small : FuelRate.Small c (fuelBits c N U)
  price : c.price ≤ fuelCost c N U
  cost : FuelRate.cost c ≤ fuelCost c N U
  result : Rows (resultBits c U) c.result

theorem priced (len : c.R ≤ N) (rows : Rows U c.raw) : Priced c N U := by
  have width := rows_iff.mp rows
  have input : FuelRate.inputBits c ≤ fuelBits c N U := by
    rw [input_eq, fuelBits, Moves.bits_eq]
    exact Nat.add_le_add (Nat.add_le_add_left width _) (Nat.size_le_size len)
  have cost : FuelRate.cost c ≤ fuelCost c N U := by
    apply Nat.mul_le_mul _ (FuelRate.unit_mono input)
    unfold FinishRate.count
    gcongr
  refine ⟨len, rows, input, (FuelRate.small c).mono input, (FuelRate.price_le c).trans cost, cost, ?_⟩
  rw [rows_iff, resultBits, Moves.bits_eq, FuelRate.correctionCap_eq]
  exact c.coords.trans (Nat.add_le_add_right (Nat.add_le_add_right (max_le_max width le_rfl) _) _)

/-- Any supported list can be sent to the actual postprocessor. The
other fields of the call need no validity hypotheses for the estimate. -/
theorem forest_price {A : Basis m (15*d+r)} {xs : Child A Q n} {zs : List (Coeff (15*d+r))}
    (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support)
    (plan : CorrSpace.Plan) (us : List (Coeff (15*d+r))) (p x y : ℕ) (num den : ℤ) (pc : ℕ) :
    let call : Call := ⟨m,15*d+r,plan,A,t,us,zs,p,a,d,x,y,num,den,pc⟩
    Priced call (rootCount n d a R) (Y + increment m (15*d+r) n W V (Forest.depth A Q n+1)) := by
  intro call
  obtain ⟨len, rows⟩ := forest full ha ht pos hv hn hy hz
  rw [← rootCount_eq] at len
  exact priced len rows

/-- Direct specialization for the driver's runtime split at an arbitrary
positive scale, including unsupported grid positions. -/
theorem raw_price {A : Basis m n} {zs : List (Coeff n)} (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q)
    (hz : zs ∈ (ForestInput.raw A t Q RecPlan.fair d a b).support)
    (plan : CorrSpace.Plan) (us : List (Coeff n)) (p x y : ℕ) (num den : ℤ) (pc : ℕ) :
    let call : Call := ⟨m,n,plan,A,t,us,zs,p,a,d,x,y,num,den,pc⟩
    Priced call (rootCount n d a (ForestInput.count n b)) (total m n n W V) := by
  intro call
  obtain ⟨len, rows⟩ := raw full ha ht pos hv hz
  rw [← rootCount_eq] at len
  exact priced len rows

/-- Every existing live placement, with arbitrary old workspace. In
particular the actual bill, the frame, and the final signed coefficients
are certified for one execution of the fixed 790-instruction caller. -/
theorem Priced.run (h : Priced c N U) (load : FuelRate.Ready c s)
    (here : Guest.Placed P s.pc (ListFuel.program s.pc)) :
    let w := fuelBits c N U + correctionCap c
    ∃ z k, FuelRate.Return c P s z k w (fuelCost c N U) ∧
      LinftySVP.Algorithm.run P k s = PMF.pure z ∧ DenomRAM.Billed P s z k ∧
      SameOutside (FuelRate.footprint c) s.mem z.mem ∧
      k ≤ z.time-s.time ∧ z.time-s.time ≤ fuelCost c N U ∧
      TrimRAM.readRows c.n z.mem = c.result ∧
      ∀ y ∈ TrimRAM.readRows c.n z.mem, ∀ j, bits (y j) + 1 ≤ resultBits c U + 1 := by
  intro w
  obtain ⟨z,k,path⟩ := FuelRate.placed load here
  have sm : FuelRate.Small c w := h.small.mono (Nat.le_add_right ..)
  have cap : c.cap ≤ w := (FuelRate.correctionCap_eq c).ge.trans (Nat.le_add_left ..)
  refine ⟨z,k,path.returned sm cap h.price,path.law,path.bill,path.frame,path.price.1,
    path.price.2.trans h.price,path.out.rows,?_⟩
  rw [path.out.rows]
  exact h.result.signed

/-- The scalar multiplier has rate zero when the other incoming widths
and the coefficient allowance do. The occurrence count itself may have
any finite rate. -/
theorem fuel_rate {C : ℕ → ℕ → Call} {K B : Cost} {ρ σ : ℝ}
    (other : HasRate (fun n L => otherBits (C n L)) 0)
    (count : HasRate K ρ) (width : HasRate B 0)
    (work : HasRate (fun n L => FinishRate.count (K n L) (C n L).K (correctionCap (C n L))) σ) :
    HasRate (fun n L => fuelBits (C n L) (K n L) (B n L)) 0 ∧
      HasRate (fun n L => fuelCost (C n L) (K n L) (B n L)) σ := by
  have h : HasRate (fun n L => fuelBits (C n L) (K n L) (B n L)) 0 := by
    simp only [fuelBits, Moves.bits_eq]
    exact (other.add width).add (LinkRate.addressBits_rate count)
  exact ⟨h, LinkRate.mul_zero_rate work (FuelRate.unit_rate h)⟩

#print axioms rootCount
#print axioms otherBits
#print axioms fuelBits
#print axioms fuelCost
#print axioms resultBits
#print axioms ListFuel.program
#print axioms rootCount_eq
#print axioms count_size
#print axioms Priced
#print axioms replace_raw
#print axioms input_eq
#print axioms priced
#print axioms forest_price
#print axioms raw_price
#print axioms Priced.run
#print axioms fuel_rate

end CVPRelease.RootDigits
