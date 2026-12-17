import ExactCVP.ReleaseMoveInit
import ExactCVP.ReleaseIssuedClip

/-! # The caller and the allocation for one complete movement draw -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Memory Program State bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open MoveInit (q)

/-- The exclusive upper end of each interval is the start of the next. -/
def z (P n h : ℕ) := MoveInit.next P n h
def r (P m n h : ℕ) := z P n h + m
def p (P m n h : ℕ) := r P m n h + QueryRAM.count m n

/-- Only the two old intervals are caller allocations. -/
structure Arena (P b o m n : ℕ) : Prop where
  sourceHigh : 258 ≤ b
  outputHigh : 258 ≤ o
  sourceEnd : b + m*n ≤ P
  outputEnd : o + n ≤ P
  apart : Disjoint (rg b (m*n)) (rg o n)

/-- These five registers survive the entire random prefix. -/
structure Caller (m b u o : ℕ) (e : ℤ) (a : Memory) : Prop where
  rows : a 100 = (m : ℤ)
  source : a 101 = (b : ℤ)
  scale : a 102 = e
  exponent : a 103 = (u : ℤ)
  output : a 104 = (o : ℤ)

/-- There is no restriction on old scratch or destination contents. -/
structure Entry (P b o u h : ℕ) (e : ℤ) {m n : ℕ} (X : Mat m n) (a : Memory) : Prop where
  arena : Arena P b o m n
  first : MoveInit.Entry a P n h
  caller : Caller m b u o e a
  left : Edge.TableAt a b X
  free : Guest.Clean P a

variable {P b o m n h u : ℕ} {a t : Memory} {e : ℤ} {X : Mat m n}

theorem order (P m n h : ℕ) :
    P ≤ q P n h ∧ q P n h + n*n = z P n h ∧
    z P n h + m = r P m n h ∧ r P m n h + QueryRAM.count m n = p P m n h :=
  ⟨by unfold q MoveInit.r; omega,rfl,rfl,rfl⟩

theorem Arena.high (d : Arena P b o m n) : 258 ≤ P :=
  d.outputHigh.trans ((Nat.le_add_right ..).trans d.outputEnd)

theorem Arena.layout (d : Arena P b o m n) (h : ℕ) :
    IssuedClip.Layout b (q P n h) (r P m n h) (p P m n h) (z P n h) o m n := by
  obtain ⟨lo,eq₁,eq₂,eq₃⟩ := order P m n h
  have := d.sourceEnd
  have := d.outputEnd
  have := d.sourceHigh
  have := d.outputHigh
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega,eq₃.le,
    apart_disjoint (.inl (by omega)),apart_disjoint (.inl (by omega))⟩,
    d.sourceHigh,by omega,d.outputHigh,by omega,by omega,
    apart_disjoint (.inl (by omega)),d.apart,apart_disjoint (.inl eq₁.le),
    apart_disjoint (.inr (by omega)),apart_disjoint (.inr eq₂.le),
    apart_disjoint (.inr (by omega)),apart_disjoint (.inr (by omega))⟩

theorem Caller.keep (c : Caller m b u o e a)
    (fr : ∀ i, 100 ≤ i → i < 200 → t i = a i) : Caller m b u o e t :=
  ⟨(fr 100 (by decide) (by decide)).trans c.rows,(fr 101 (by decide) (by decide)).trans c.source,
   (fr 102 (by decide) (by decide)).trans c.scale,(fr 103 (by decide) (by decide)).trans c.exponent,
   (fr 104 (by decide) (by decide)).trans c.output⟩

/-- The uniform next base is independent of every random choice, even the wire length. -/
def limit (P h : ℕ) (A : Basis m n) :=
  Issued.frontier (p P m n h) (SvcRate.queryWidth ((svpBits A).length + h))

theorem bank_le (P h : ℕ) (A : Basis m n) : p P m n h ≤ limit P h A :=
  (IssuedClip.before_table ..).trans (Nat.le_add_right ..)

theorem next_le (P : ℕ) (A : Basis m n) (full : LinearIndependent ℚ A.col)
    (x : NetTape.Tape n h) :
    IssuedClip.nextBank (p P m n h) (NetTape.prepare A h x) ≤ limit P h A := by
  cases plan : NetTape.prepare A h x with
  | padding | rejected => exact bank_le P h A
  | ask c =>
    obtain ⟨_,_,_,width,_⟩ := NetTape.prepare_legal A full plan
    exact Issued.frontier_mono width

/-- Linear growth with the number of draws, including the two quadratic reply buffers. -/
def increment (h : ℕ) (A : Basis m n) :=
  let l := SvcRate.queryWidth ((svpBits A).length + h)
  NetTape.length n h + n + n*n + m + (2 + 2*(m*n)) + 2 + l + 2*(l*l)

theorem limit_eq (P h : ℕ) (A : Basis m n) : limit P h A = P + increment h A := by
  unfold limit increment Issued.frontier Issued.dst Issued.out ShortBits.cap p r z
    MoveInit.next q MoveInit.r QueryRAM.count
  dsimp only
  omega

end CVPRelease.MoveOne
