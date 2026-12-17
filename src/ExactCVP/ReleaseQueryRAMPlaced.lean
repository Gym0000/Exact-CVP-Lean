import ExactCVP.ReleaseQueryRAMBill

/-! # The placed returning contract and its price -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.Machine.Primitives (coinFree)

variable {P : Program} {x y v : State} {E : Finset ℕ} {t : Text} {j b : ℕ}

/-- Closed polynomial price in the operand width, address length and step budget. -/
def charge (hi L b fuel : ℕ) :=
  let a := DenomRAM.addrLen (max hi L)
  (1 + 3*a + (b+a+3)^2) * fuel

theorem charge_eq (W : Window) (L fuel : ℕ) :
    charge W.hi L W.width fuel = W.unit L * fuel := by
  rw [charge, DenomRAM.addrLen_eq]
  rfl

/-- A single return witness controls the time, prefix writes, residual fuel and
exact sequence of instruction charges. The width bound on transient values
also covers intermediate writes to scratch and dirty destination words. -/
structure Returned (W : Window) (P : Program) (x y : State) (t : Text)
    (k b : ℕ) (E : Finset ℕ) : Prop where
  pc : y.pc = x.pc + (lowered t).size
  live : y.halted = false
  steps : k ≤ b
  law : run P k x = PMF.pure y
  bill : DenomRAM.Billed P x y k
  span : ∀ L, x.pc + (lowered t).size ≤ L → Span W L P x y k
  pre : PrefixIn t x.mem k E
  targets : WritePrefix P x k E
  frame : SameOutside E x.mem y.mem
  time : y.time ≤ x.time + charge W.hi y.pc W.width b

theorem place {post : Memory → Prop} (h : Runs W t x.mem b E post)
    (det : coinFree (lowered t) = true) (live : x.halted = false)
    (here : At P x.pc (fragment ctl (lowered t) x.pc)) :
    ∃ y k, Returned W P x y t k b E ∧ post y.mem := by
  obtain ⟨u,k,path,bound,result,fr,pre⟩ := h
  obtain ⟨y,mem,pc,alive,span⟩ := path x rfl
  subst u
  have spans := span P live here
  have time := (spans y.pc pc.ge).time
  have law := (spans y.pc pc.ge).run
  have ex : ExactRun W t x.mem y.mem k E := ⟨path,fr,pre⟩
  refine ⟨y,k,⟨pc,alive live,bound,law,billed ex det live here law (alive live),
    spans,pre,pre P x rfl live here,fr,?_⟩,result⟩
  rw [charge_eq]
  exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)

namespace Returned

variable (h : Returned W P x y t k b E)
include h

theorem resume (fuel : ℕ) : run P (k+fuel) x = run P fuel y := by
  rw [run_add,h.law,PMF.pure_bind]

theorem member : y ∈ (run P k x).support := by rw [h.law]; simp

theorem well (wf : WellFormed x) : WellFormed y :=
  Verdict.run_wellFormed P k wf h.member

theorem peak (wf : WellFormed x) :
    y.peak ≤ x.peak + 2 * charge W.hi y.pc W.width b := by
  have := h.time
  have := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P k x y wf h.member
  omega

theorem frame_at (hj : j ≤ k) (hv : v ∈ (run P j x).support) :
    SameOutside E x.mem v.mem := h.targets.frame _ hj _ hv

theorem live_at (hj : j ≤ k) (hv : v ∈ (run P j x).support) :
    v.halted = false := MatVec.live_prefix h.law h.live hj hv

theorem temps_at (hj : j ≤ k) (hv : v ∈ (run P j x).support) (a : ℕ) :
    v.mem a = x.mem a ∨ bits (v.mem a) ≤ charge W.hi y.pc W.width b :=
  (prefix_word h.law h.time hj hv a).2

end Returned

theorem query_placed (lay : Layout W p q r m n) (inp : Input p q r e X D x.mem)
    (rep : Represents X e A) (bound : Bounds w e X D) (hw : width m n w ≤ W.width)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ y k, Returned W P x y queryText k (ticks m n w) (writes r m n) ∧
      Output r w (Rect.computeQuery A D) y.mem ∧ Input p q r e X D y.mem :=
  place (query_run lay inp rep bound hw) deterministic live here

/-- A canonical window takes its size from the real endpoints and its payload
width from the dimensions and the input bound alone. -/
def high (p q r m n : ℕ) := max (p+m*n) (max (q+n*n) (r+count m n))
def window (p q r m n w : ℕ) := DenomRAM.window (high p q r m n) (width m n w)

theorem canonical (hp : 256 < p) (hq : 256 < q) (hr : 256 < r)
    (left : Disjoint (rg p (m*n)) (rg r (count m n)))
    (right : Disjoint (rg q (n*n)) (rg r (count m n))) :
    Layout (window p q r m n w) p q r m n :=
  ⟨hp,hq,hr,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),left,right⟩

#print axioms charge
#print axioms query_placed
#print axioms Returned.temps_at

end CVPRelease.QueryRAM
