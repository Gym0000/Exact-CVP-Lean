import ExactCVP.ReleaseDirectPickSpace

/-! # A caller price set before the survivor count is known -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

variable {m n p a d x y : ℕ} {H : Program} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ} {s z : State} {plan : Plan}

/-- Bound for the bit length of the incoming picker frontier, before
correction and parity reduction. The three exponential intervals contribute
only the rank in the address price. -/
def frontierBits (plan : Plan) (m n K R : ℕ) :=
  CorrSpace.addressBudget plan m n K R 0 + m.size + n.size + R.size + n + 12

theorem returned_bits (plan : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d x y : ℕ) (b q : ℤ) :
    (returned plan A t us raw a d x y b q).free.size ≤
      frontierBits plan m n us.length raw.length := by
  let c := actual plan A d x y
  let desc := ListReturn.layout c A t us raw a d b q
  let k := (CleanList.survivors A t us raw c.cap).length
  have lim : k ≤ raw.length := List.length_filterMap_le ..
  have addr : desc.free.size ≤ CorrSpace.addressBudget plan m n us.length raw.length 0 :=
    (Nat.size_le_size (le_max_left ..)).trans
      (CorrSpace.address_le plan m n us.length raw.length 0)
  apply (CleanSetup.endpoint_bits desc k m n).trans
  unfold frontierBits
  have := Nat.size_le_size lim
  omega

/-- The bound for just the added search uses the number of raw roots at
most linearly. This rate can also be applied at the exact output count. -/
def perRow (plan : Plan) (m n K R w pc : ℕ) :=
  let addr := frontierBits plan m n K R + R.size + n.size + pc.size + 9
  let W := 4*width w R + 2*n.size + m.size + addr + 5
  80*(m+1)*(n+1)*(1 + 3*addr + (W+1)^2)

theorem price_output (plan : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d x y : ℕ) (b q : ℤ) (w pc : ℕ) :
    let D := returned plan A t us raw a d x y b q
    let u := (output A t us raw a d x y b q).length
    price D u m n w pc ≤ (u+1)*perRow plan m n us.length raw.length w pc := by
  intro D u
  have count : u.size ≤ raw.length.size := Nat.size_le_size (output_count ..)
  have high : D.free.size ≤ frontierBits plan m n us.length raw.length :=
    returned_bits plan A t us raw a d x y b q
  simp only [price,unit,word,address,perRow,width]
  gcongr

/-- Charged time and step budget for the complete path with a refresh.
All arguments are from the original call. -/
def coldBudget (plan : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (p a d x y : ℕ) (b q : ℤ) (pc : ℕ) :=
  ListFuel.price plan A t us raw p a d x y b q pc +
    Transfers.price links (m.size + n.size + plan.matrix.size + plan.target.size) +
    (raw.length+1)*perRow plan m n us.length raw.length (digits plan A t us raw d x y) (pc+795)

theorem cold_bound (plan : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (p a d x y : ℕ) (b q : ℤ) (pc : ℕ) :
    let D := returned plan A t us raw a d x y b q
    let u := (output A t us raw a d x y b q).length
    let w := digits plan A t us raw d x y
    ListFuel.price plan A t us raw p a d x y b q pc + refreshPrice D m n +
      price D u m n w (pc+795) ≤ coldBudget plan A t us raw p a d x y b q pc := by
  intro D u w
  apply Nat.add_le_add le_rfl
  exact (price_output plan A t us raw a d x y b q w (pc+795)).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (output_count ..) 1))

theorem local_mono {C B : ℕ} (h : Local H s z C) (le : C ≤ B) : Local H s z B := by
  obtain ⟨j,lim,law⟩ := h.run
  exact ⟨⟨j,lim.trans le,law⟩,h.time.trans (Nat.add_le_add_left le _),h.live⟩

theorem choose_output (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d x y : ℕ) (b q : ℤ) :
    CleanList.choose A t (output A t us raw a d x y b q) =
      CleanList.solve A t ((x:ℚ)/y) ((b:ℚ)/q) d a us raw := by
  rw [CleanList.solve,CleanList.program_eq,output]

#print axioms returned_bits
#print axioms price_output
#print axioms cold_bound
#print axioms choose_output

end CVPRelease.DirectPick
