import ExactCVP.ReleaseRiseFrameChain

/-! # One emission conditional on the child produced by the preceding stage -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}
open Spine (Frame)
open PickScan (Fraction)
open SpineRAM (top)
variable {N d l old : ℕ} {q : Fraction} {fs : List (Frame N)} {hj : j < fs.length}
  {ch : List (Coeff l)}

variable {M : Metadata} {hi : i+1 < fs.length} {pc limit cost : ℕ}
  {childLaw : PMF (List (Coeff l))} {law : List (Coeff l) → PMF (List (Coeff k))}
  {ν : PMF (Exit (List (Coeff l)))}

/-- A common budget allows different actual frontiers, old child addresses,
and original saved widths on different input branches. -/
structure Start (M : Metadata) (d : ℕ) (q : Fraction) (fs : List (Frame N))
    (i : ℕ) (hi : i+1 < fs.length) (pc limit w : ℕ) (ch : List (Coeff l)) (s : State) : Prop where
  here : s.pc = pc
  live : s.halted = false
  fit : savedWidth s.mem ≤ w
  data : ∃ F old, F ≤ limit ∧ Ascending M d F old q fs i hi ch s.mem

/-- The output records the child law's actual input branch as well as
the data needed to read the next descriptor. -/
structure Complete (H : Program) (slot : Slot) (M : Metadata) (d : ℕ) (q : Fraction)
    (fs : List (Frame N)) (i : ℕ) (hi : i+1 < fs.length) (pc : ℕ)
    (ν : PMF (Exit (List (Coeff l)))) (xs : List (Coeff k)) (z : State) : Prop where
  pc_eq : z.pc = pc+(program slot pc).length
  live : z.halted = false
  next : Next M d q fs (i+1) xs z.mem
  read : readback k z.mem = xs
  origin : ∃ e ∈ ν.support, ∃ F old, Ascending M d F old q fs i hi e.value e.state.mem ∧
    Delivered H slot F e.state xs z

/-- It suffices to implement the positioned kernel for each supported
child. No independence assumption is made about past physical states. -/
def Kernel (H : Program) (slot : Slot) (M : Metadata) (d : ℕ) (q : Fraction)
    (fs : List (Frame N)) (i : ℕ) (hi : i+1 < fs.length) (pc r budget : ℕ)
    (ν : PMF (Exit (List (Coeff l)))) (law : List (Coeff l) → PMF (List (Coeff k))) : Prop :=
  ∀ e ∈ ν.support, ∀ F old, Ascending M d F old q fs i hi e.value e.state.mem →
    ∀ x : State, x.pc = pc+31 → x.halted = false → Call F e.state.mem x.mem →
      Ascending M d (F+9) old q fs i hi e.value x.mem →
      Guest.Placed H x.pc (slot x.pc) →
      ∃ μ, Stage H x budget (law e.value) (Bounded F (x.pc+(slot x.pc).length) r x.mem) μ

theorem time_mono (h : F ≤ limit) (fit : savedWidth m ≤ w) :
    timeBound F (savedWidth m) r budget ≤ timeBound limit w r budget := by
  have le : addressBits F ≤ addressBits limit := Nat.size_le_size h
  rw [time_formula,time_formula]
  omega

theorem conditional
    (first : Stage H s cost childLaw (Start M d q fs i hi pc limit w) ν)
    (site : Guest.Placed H pc (program slot pc))
    (kernel : Kernel H slot M d q fs i hi pc r budget ν law) :
    ∃ μ, Stage H s (cost + timeBound limit w r budget) (childLaw.bind law)
        (Complete H slot M d q fs i hi pc ν) μ ∧
      μ.map (fun e => readback k e.state.mem) = childLaw.bind law := by
  have step (e : Exit (List (Coeff l))) (he : e ∈ ν.support)
      (input : Start M d q fs i hi pc limit w e.value e.state) :
      ∃ μ, Stage H e.state (timeBound limit w r budget) (law e.value)
        (Complete H slot M d q fs i hi pc ν) μ := by
    obtain ⟨F,old,bound,h⟩ := input.data
    have pl : Guest.Placed H e.state.pc (program slot e.state.pc) := by rw [input.here]; exact site
    have worker : Worker H slot F r budget e.state (law e.value) := by
      intro x atPC live call placed
      rw [input.here] at atPC
      exact kernel e he F old h x atPC live call (h.at_call call) placed
    obtain ⟨μ,one,_⟩ := stage h.entry input.live pl worker
    have le := time_mono (r := r) (budget := budget) bound input.fit
    refine ⟨μ,one.segment.weaken le,one.law,?_⟩
    intro z hz
    obtain ⟨done,time⟩ := one.post z hz
    have loc := done.1
    rw [input.here] at loc
    exact ⟨⟨loc,done.2.1,(h.returned done).1,done.2.2.2.1,e,he,F,old,h,done⟩,
      time.trans (Nat.add_le_add_left le _)⟩
  obtain ⟨μ,all⟩ := first.follow law step
  exact ⟨μ,all,Eq.trans (CVPRelease.Repeat.map_on fun e he => (all.post e he).1.read) all.law⟩

#print axioms time_mono
#print axioms conditional

end CVPRelease.RiseFrame
