import ExactCVP.ReleasePickLoopRuns

/-! # Host placement, exact instruction prices and polynomial resource bounds -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

variable {entry z : State} {P : Program} {L : ℕ}

/-- B is the bit length of n. F is the maximum magnitude length of any
numerator or denominator, including the two variance fields. -/
def widthBound (F B : ℕ) := 36*(F + (B+2) + 24*Nat.pow (B+2) 4 + 1) + 3

def stepBound (m B : ℕ) := 23 + 6*(B+2) + Nat.pow (B+2) 3 * (47+34*m)

/-- A is the sum of pointer, stride, length and code-bound bit lengths plus 16. -/
def timeBound (m F B A : ℕ) :=
  (1+3*A+Nat.pow (widthBound F B + A + 3) 2) * stepBound m B

def wordBound (F B A : ℕ) := 2*(widthBound F B + A + 2)+1

def extraBound (F B A : ℕ) := 35*(wordBound F B A + 10)

theorem width_eq (a : Fin m → Fraction) (p : Fraction) (n : ℕ) :
    pairWidth (uniformBits a p n) = widthBound (fieldBits a p) (ScalarBounds.bits n) := by
  rw [pairWidth_eq]
  rfl

theorem ticks_le (m n : ℕ) : ticks m n ≤ stepBound m (ScalarBounds.bits n) := by
  rw [ticks, stepBound, ScalarBounds.bits_eq_size, Pick.count_eq]
  have h := ell_bits n
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3))

/-- The host may extend past L. Only the placed fragment has to fit. -/
theorem text_placed (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false) :
    ∃ z, Answer a d p xs s n z.mem ∧
      ∀ P, At P entry.pc (fragment ctl (lowered text) entry.pc) →
        ∀ L, entry.pc+110 ≤ L → Execution (searchWindow a d p n) text writes P entry z
          (fuel xs s n) (ticks m n) L := by
  have size : (lowered text).size ≤ (searchWindow a d p n).hi := by
    rw [text_size]
    change 110 ≤ cells d m
    unfold cells
    omega
  have reg : ∀ r ∈ writes, r ≤ 256 := by intro r hr; rw [mem_writes] at hr; omega
  obtain ⟨z, k, ans, go⟩ := PickScan.placed text_checked size reg
    (intrinsic hn sep hx hs src) live
  obtain ⟨_, path, _⟩ := exact_run (tight ..) hn sep hx hs src
  refine ⟨z, ans, fun P code L lim => ?_⟩
  have e := go P code L lim
  rw [Attempt.steps_unique e.path path] at e
  exact e

/-- Simultaneous bounds on the host trajectory. A dirty word that has not
been changed need not fit the bound. The frame includes all strided data. -/
structure Budget (a : Fin m → Fraction) (d : Arrays) (p : Fraction) (n : ℕ)
    (P : Program) (entry z : State) (k L : ℕ) : Prop where
  steps : k ≤ stepBound m (ScalarBounds.bits n)
  time : z.time ≤ entry.time + timeBound m (fieldBits a p) (ScalarBounds.bits n) (addrBits d m L)
  prefixBound : ∀ j ≤ k, ∀ v ∈ (run P j entry).support,
    let B := ScalarBounds.bits n
    let F := fieldBits a p
    let A := addrBits d m L
    Source a d p n v.mem ∧ SameOutside writes entry.mem v.mem ∧
    (∀ r, v.mem r = entry.mem r ∨ bits (v.mem r) ≤ wordBound F B A) ∧
    space v.mem ≤ space entry.mem + extraBound F B A ∧
    v.peak ≤ max entry.peak (space entry.mem + extraBound F B A)

theorem budget {k : ℕ} (sep : Apart d m writes) (src : Source a d p n entry.mem)
    (e : Execution (searchWindow a d p n) text writes P entry z k (ticks m n) L) :
    Budget a d p n P entry z k L := by
  unfold searchWindow at e
  obtain ⟨count, time, _, words⟩ := e.budget (ticks_le m n)
  rw [width_eq] at time words
  refine ⟨count, time, ?_⟩
  intro j hj v hv B F A
  have fr := e.preserved hj hv
  have wd : ((window d m (pairWidth (uniformBits a p n))).env 0).width ≤
      widthBound F B + A + 2 := by
    rw [width_eq]
    apply Nat.add_le_add_right
    exact Nat.add_le_add_left ((Nat.size_le_size (max_le_max_left (cells d m)
      (Nat.zero_le L))).trans (addr_le ..)) _
  have grow : extra writes.card ((window d m (pairWidth (uniformBits a p n))).env 0).width ≤
      extraBound F B A := by
    rw [card_writes, extra, extraBound, wordBound]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨_, sp, peak⟩ := e.resources j hj v hv
  exact ⟨src.frame sep fr, fr, words j hj v hv, sp.trans (Nat.add_le_add_left grow _),
    peak.trans (max_le_max_left _ (Nat.add_le_add_left grow _))⟩

#print axioms widthBound
#print axioms stepBound
#print axioms timeBound
#print axioms wordBound
#print axioms extraBound
#print axioms text_placed
#print axioms budget

end CVPRelease.PickLoop
