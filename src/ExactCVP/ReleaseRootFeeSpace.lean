import ExactCVP.ReleaseRootReturn
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseGridArgs

/-! # Exact reservations and signed outputs on both return paths -/

namespace CVPRelease.RootFee

open RootReturn (Data)
open Spec (Coeff)
open LinftySVP.Algorithm (bits)
open FinishRate (correctionCells rowWidth rowWidth_le)

variable {m n : ℕ}

/-- The caller begins immediately after the reload. -/
def call (D : Data m n) (B F : ℕ) (raw : List (Coeff n)) (pc : ℕ) : FuelRate.Call :=
  ⟨m,n,D.plan B F,D.A,D.t,D.us,raw,D.fields,D.a,D.d,D.x,D.y,D.b,D.q,pc+46⟩

/-- The reserved address intervals for the parity dictionaries. -/
def dictionaries (n : ℕ) := 3 * Nat.pow 2 n

/-- Additional cells at the list exit with u corrected survivors. -/
def listCells (m n R K u : ℕ) := correctionCells m n R K + 5*u + 2*(u*n)

/-- Additional cells after choosing from v returned rows. -/
def pickCells (n v : ℕ) := n + v*n + v + n

/-- Upper bound outside the three sparse intervals for either path. -/
def extra (m n R K : ℕ) := listCells m n R K R + pickCells n R

def reserve (m n R K : ℕ) := dictionaries n + extra m n R K

theorem extra_mono {m' R K R' K' : ℕ} (hm : m ≤ m') (hr : R ≤ R') (hk : K ≤ K') :
    extra m n R K ≤ extra m' n R' K' := by
  unfold extra listCells correctionCells pickCells
  gcongr

variable (D : Data m n) (B F : ℕ) (raw : List (Coeff n))

theorem output_eq (pc : ℕ) : D.out raw = (call D B F raw pc).result :=
  (call D B F raw pc).result_eq.symm

theorem winner_eq : D.answer raw = CleanList.choose D.A D.t (D.out raw) :=
  (DirectPick.choose_output ..).symm

theorem winner_cases : D.answer raw = 0 ∨ D.answer raw ∈ D.out raw := by
  rw [winner_eq]
  by_cases e : D.out raw = []
  · left
    rw [e,CleanList.choose_nil]
  · obtain ⟨_,hi,_⟩ := (CleanList.choose_first D.A D.t e).2
    exact .inr (List.mem_of_getElem? hi)

/-- Absolute positions, with the actual survivor and return counts distinguished. -/
theorem allocation :
    let u := (call D B F raw 0).kept.length
    let v := (D.out raw).length
    let site := D.site B F raw
    v ≤ u ∧ u ≤ raw.length ∧
    site.free = F + dictionaries n + listCells m n raw.length D.us.length u ∧
    DirectPick.finish site v n = site.free + pickCells n v := by
  intro u v site
  have h := (call D B F raw 0).lengths
  rw [← output_eq] at h
  refine ⟨h.1,h.2,?_,?_⟩
  · have e : site.free = F + FinishRate.cells m n raw.length D.us.length u :=
      (call D B F raw 0).cursor.1
    rw [e,FinishRate.cells,listCells,dictionaries]
    omega
  · simp only [DirectPick.finish,pickCells,Nat.add_assoc]

/-- The sparse reservation persists even when the final cutoff rejects everything. -/
theorem increments :
    let site := D.site B F raw
    let endAt := DirectPick.finish site (D.out raw).length n
    F ≤ site.free ∧ site.free ≤ endAt ∧
    dictionaries n ≤ site.free - F ∧ site.free - F ≤ endAt - F ∧
    endAt - F ≤ reserve m n raw.length D.us.length := by
  intro site endAt
  obtain ⟨vu,ur,e,f⟩ := allocation D B F raw
  have vr := vu.trans ur
  have h : listCells m n raw.length D.us.length (call D B F raw 0).kept.length +
      pickCells n (D.out raw).length ≤ extra m n raw.length D.us.length := by
    unfold extra listCells pickCells
    gcongr
  change site.free = _ at e
  change endAt = site.free + _ at f
  unfold reserve
  omega

/-- This inequality uses only the two input widths and the binary size
of the actual displacement cap. It includes the zero fallback. -/
theorem output_digits (pc : ℕ) :
    let c := call D B F raw pc
    let w := max (rowWidth raw) (rowWidth D.us) + c.cap.size + 1
    (∀ x ∈ D.out raw, ∀ i, bits (x i) ≤ w) ∧ (∀ i, bits (D.answer raw i) ≤ w) := by
  intro c w
  have rows : rowWidth (D.out raw) ≤ w := by
    rw [output_eq D B F raw pc]
    exact c.coords
  refine ⟨rowWidth_le.mp rows,?_⟩
  rcases winner_cases D raw with h | h
  · rw [h]
    exact fun _ => Nat.zero_le _
  · exact rowWidth_le.mp rows _ h

#print axioms call
#print axioms reserve
#print axioms allocation
#print axioms increments
#print axioms output_digits

end CVPRelease.RootFee
