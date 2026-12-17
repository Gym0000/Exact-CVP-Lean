import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseOutStream
import ExactCVP.ReleaseSigned

/-!
# Resident interface for the adaptive signed minimum search

Machine inputs are three dense, consecutive squares AB, BC, CA.
The query generator emits AB, BC, AC and the dimension field. Slot 212
holds the encoded input base, 213 the raw query base, and 204 the wire
destination. The program must preserve these through a vote.
-/
namespace CVPRelease.BlockABI
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib (WordsAt)

variable {N P : ℕ}

def SignedAt (m : Memory) (src : ℕ) (A B C : Edge N) : Prop :=
  CVPRelease.Edge.TableAt m src A ∧ CVPRelease.Edge.TableAt m (src+N*N) B ∧
    CVPRelease.Edge.TableAt m (src+N*N+N*N) C

def Encoded (m : Memory) (base : ℕ) (x : Block N) : Prop :=
  SignedAt m base (fun i j => (x.ab i j : ℤ)) (fun i j => (x.bc i j : ℤ))
    (fun i j => (x.ca i j : ℤ))

structure Request (m : Memory) (N P base dst D r l target : ℕ) (rhs : ℤ) : Prop where
  dim : m 210 = (N:ℤ)
  side : m 211 = (P:ℤ)
  source : m 212 = (base:ℤ)
  fields : m 213 = (dst:ℤ)
  denom : m 214 = (D:ℤ)
  multiplier : m 215 = (r:ℤ)
  shift : m 242 = (Int.pow 2 l)
  goal : m 243 = (target:ℤ)
  test : m 244 = rhs

structure Fields (m : Memory) (dst : ℕ) (q : Walk.Query P) : Prop where
  base : m 202 = (dst:ℤ)
  count : m 203 = (OutStream.zwtCount P:ℤ)
  data : WordsAt m dst (OutStream.zwtFields q.1 q.2.1 q.2.2)

def Result (m : Memory) : Option (Coord N) → Prop
  | none => m 250 = 0
  | some p => m 250 = 1 ∧ m 251 = p.1.val ∧ m 252 = p.2.1.val ∧ m 253 = p.2.2.val

def observe (N : ℕ) (m : Memory) : Option (Coord N) :=
  if m 250 = 1 then
    if h : (m 251).toNat < N ∧ (m 252).toNat < N ∧ (m 253).toNat < N then
      some (⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2⟩)
    else none
  else none

theorem observe_result (m : Memory) {p : Option (Coord N)} (r : Result m p) :
    observe N m = p := by
  cases p with
  | none =>
    change m 250 = 0 at r
    simp [observe,r]
  | some p =>
    obtain ⟨b,x,y,z⟩ := r
    simp [observe,b,x,y,z]

end CVPRelease.BlockABI
