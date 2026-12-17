import ExactCVP.ReleasePivotUseHandoff

/-!
# An explicit window and polynomial price independent of the active cutoff
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

namespace Packed

/-- All buffers are sized from the original dimensions. Reserve n entries
and n² cells for C5 even when the reverse scan will use fewer. -/
def rect (m n : ℕ) := 258 + 2*(m*n+m)
def src (m n : ℕ) := rect m n + (m*n+m)
def vec (m n : ℕ) := src m n + n
def mat (m n : ℕ) := vec m n + n
def square (m n : ℕ) := mat m n + n*n
def dst (m n : ℕ) := square m n + n*n
def limit (m n : ℕ) := dst m n + m*n

theorem limit_eq (m n : ℕ) : limit m n = 258 + 4*m*n + 3*m + 2*n + 2*n*n := by
  unfold limit dst square mat vec src rect
  ring

/-- w is the public CVP bit length, b the signed coefficient encoding width. -/
def width (n w b : ℕ) := 2*b + (1+n*(b+1)) + 2 + w + n.size
def window (m n w b : ℕ) : Window := ⟨258,limit m n,width n w b,by decide⟩
def ticks (m n b : ℕ) :=
  22*(m*n+m)+10 + (14*n+8 + 64*(b+2)^8 +
    (39*n*n+9*n+7 + (m*(14*n*n+13*n+9)+7)))
def price (m n w b L : ℕ) :=
  1 + 3*(max (limit m n) L).size + (width n w b+(max (limit m n) L).size+3)^2

variable {m n w b : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {B : Spec.Basis m n} {t : Fin m → ℚ} {P : Prog} {x : RamState}

theorem covers_width (w : ℕ) (i : Fin n) (z : Fin (n-i.val) → ℤ) :
    totalWidth n w z ≤ width n w (C5.zwidth z) := by
  have hw := LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.magnitude_size z
  have := Nat.mul_le_mul (Nat.sub_le n i.val) (Nat.add_le_add_right hw 1)
  unfold totalWidth requiredWidth width
  omega

theorem covers_ticks (m : ℕ) (i : Fin n) (z : Fin (n-i.val) → ℤ) :
    fullTicks m n z ≤ ticks m n (C5.zwidth z) := by
  rw [fullTicks,DenomRAM.ticks_eq,applyTicks,block_ticks,mul_ticks,scanTicks,C5.arithmeticFee,ticks]
  omega

def c5 (m n w b : ℕ) (i : Fin n) (z : Fin (n-i.val) → ℤ) :
    Layout (window m n w b) (active z) where
  vec := vec m n
  mat := mat m n
  above := by unfold vec src rect; omega
  separate := by
    have := Pivot.active_le z
    unfold mat
    omega
  room := by
    have h : active z ≤ n := (Pivot.active_le z).trans (Nat.sub_le ..)
    have := Nat.mul_le_mul h h
    simp only [window,limit,dst,square]
    omega

theorem layout (m w b : ℕ) (i : Fin n) (z : Fin (n-i.val) → ℤ) :
    FullLayout (c5 m n w b i z) 258 (src m n) (rect m n) (square m n) (dst m n) m n (n-i.val) := by
  have h : active z ≤ n := (Pivot.active_le z).trans (Nat.sub_le ..)
  have := Nat.mul_le_mul h h
  have big : 257 < rect m n := by unfold rect; omega
  have ptr : 258 + 2*(m*n+m) = rect m n := rfl
  refine ⟨⟨by decide,big,?_,?_,apart_disjoint (Or.inl ptr.le)⟩,
    ⟨⟨⟨?_,?_,Or.inl ?_,Or.inl ?_⟩,
      ⟨⟨?_,?_,?_,?_⟩,big,?_,?_,?_,Or.inl ?_,Or.inl ?_⟩,Or.inl ?_⟩,Or.inl ?_,Or.inl ?_⟩,
    Or.inr ?_⟩
  all_goals simp only [window,c5,limit,dst,square,mat,vec,src]; omega

/-- Only the actual fields, coefficients and register descriptors are live.
The upper bound prices both memory addresses and relocated jump targets. -/
theorem release (hz : z ≠ 0) (live : x.halted = false)
    (here : At P x.pc (fragment ctl (lowered fullText) x.pc))
    (fields : WordsAt x.mem 258 ((Input.fields B t).drop 2))
    (desc : DenomRAM.Args 258 (rect m n) (m*n+m) x.mem)
    (args : Args (rect m n) (square m n) (dst m n) m i x.mem)
    (rank : x.mem 50 = (n-i.val : ℕ)) (vector : x.mem 51 = vec m n)
    (matrix : x.mem 52 = mat m n) (ptr : x.mem 53 = src m n)
    (coeff : ∀ j : Fin (n-i.val), x.mem (src m n+j.val) = z j) :
    let w := (Spec.cvpBits B t).length
    let b := C5.zwidth z
    let W := window m n w b
    let E := fullWrites (c5 m n w b i z) (rect m n) (square m n) (dst m n) m n
    ∃ y k, Returned W P x y fullText k (ticks m n b) E
        (Result (rect m n) (square m n) (dst m n) B t i z) ∧
      (∀ L, x.pc + (lowered fullText).size ≤ L → y.time ≤ x.time + price m n w b L*ticks m n b) ∧
      (∀ r j, (y.mem (addr (dst m n) n r.val j.val) : ℚ) / (y.mem 220 : ℚ) =
        FlagStep.update B i (pivot z) r j) := by
  intro w b W E
  have load : Pivot.Scan.Loaded (c5 m n w b i z) (src m n) x.mem :=
    ⟨by unfold src rect; omega,by change src m n + (n-i.val) ≤ src m n + n; omega,
     rank,vector,matrix,ptr,coeff⟩
  have h := full_run (layout m w b i z) args load hz desc fields (covers_width w i z)
  have bound := Read.widen h (Finset.Subset.refl _) (covers_ticks m i z)
  obtain ⟨y,k,out⟩ := place bound live here
  exact ⟨y,k,out,out.time,out.placed.result.unscale⟩

#print axioms release
end Packed
end CVPRelease.PivotUse
