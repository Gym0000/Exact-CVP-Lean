import ExactCVP.ReleaseCanonRowsBounds

/-! # Link directly after the 347-instruction Grid return -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm (space run_add run_one)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {x q y' : State} {i : ℕ}

open BasisGrid (fieldBase gridBase frontier)
variable {U : Tiny.Change n} {mid : State}

def linkedText : Text := .seq BasisGrid.text text
def linked (pc : ℕ) := fragment ctl (lowered linkedText) pc

def linkedWrites (a : Bases) (m n g : ℕ) :=
  BasisGrid.writes a m n g ∪ writes (frontier a m n g) m n

def linkedWindow (a : Bases) (m n w : ℕ) : Window :=
  ⟨258, nextFree (frontier a m n w) m n+n, BasisGrid.width m n w + width m n w, by decide⟩

def linkedTicks (m n w : ℕ) := BasisGrid.tickPoly m n w + (38*(m*n+m)+58)
def linkedTime (m n w F P : ℕ) :=
  BasisGrid.timePoly m n w F P + timePoly m n w (F+BasisGrid.extra m n w+1) (P+347+1)

theorem linked_size : (lowered linkedText).size = 423 := rfl
theorem linked_clean : RSA.Machine.Primitives.coinFree (lowered linkedText) = true := rfl

theorem linked_sites {pc : ℕ} (here : At P pc (linked pc)) :
    At P pc (BasisGrid.program pc) ∧ At P (pc+347) (program (pc+347)) := by
  change At P pc (fragment ctl (lowered (.seq BasisGrid.text text)) pc) at here
  exact ⟨here.first,here.second⟩

theorem linked_cost {pc : ℕ} (hg : g ≤ w) :
    timePoly m n w (frontier a m n g).size (pc+347).size ≤
      timePoly m n w (a.free.size+BasisGrid.extra m n w+1) (pc.size+347+1) := by
  have addr := Nat.size_le_size (BasisGrid.frontier_mono a m n hg)
  rw [BasisGrid.frontier_eq a m n w] at addr
  have free := addr.trans (BatchSetup.size_add ..)
  have counter := BatchSetup.size_add pc 347
  simp only [timePoly, addrPoly]
  gcongr

/-- This witness retains the physical breakpoint and both independent
execution certificates in exactly the caller's host. -/
structure Linked (P : Program) (x mid y' : State) (k : ℕ) (c : Schedule) (a : Bases)
    (X : Data m n) (y : Column m) (D : ℤ) (A B : Basis m n) (t : Fin m → ℚ)
    (U : Tiny.Change n) (w : ℕ) : Prop where
  site : At P x.pc (linked x.pc)
  grid : BasisGrid.Execution P x mid k c (cvpBits B t).length a X y D A t w
  before : BasisGrid.Payload B t a X U mid.mem
  rows : Execution P mid y' (frontier a m n (Grid.entryBits A)) w A t

theorem after_grid (grid : BasisGrid.Execution P x mid k c (cvpBits B t).length a X y D A t w)
    (pay : BasisGrid.Payload B t a X U mid.mem) (here : At P mid.pc (program mid.pc)) :
    ∃ y', Execution P mid y' (frontier a m n (Grid.entryBits A)) w A t := by
  have start := grid.start
  exact placed (of_grid start.layout grid.result pay
    (field_bound start.rep start.small start.denBits)) grid.live here

namespace Linked
variable (h : Linked P x mid y' k c a X y D A B t U w)
include h

theorem path :
    ExactRun (linkedWindow a m n w) linkedText x.mem y'.mem (k+ticks m n)
      (linkedWrites a m n (Grid.entryBits A)) := by
  have high : frontier a m n w ≤ nextFree (frontier a m n w) m n+n := by
    rw [next_eq]
    omega
  have second : nextFree (frontier a m n (Grid.entryBits A)) m n+n ≤
      nextFree (frontier a m n w) m n+n := by
    rw [next_eq, next_eq]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (BasisGrid.frontier_mono a m n h.grid.start.bound) _) _
  exact BasisGrid.join (BasisGrid.enlarge_window h.grid.path high (Nat.le_add_right ..))
    (BasisGrid.enlarge_window h.rows.path second (Nat.le_add_left ..))

theorem law : run P (k+ticks m n) x = PMF.pure y' := by
  rw [h.grid.resume, h.rows.law]

theorem pc : y'.pc = x.pc + 423 := by rw [h.rows.pc, h.grid.pc]

theorem resume (fuel : ℕ) : run P (k+ticks m n+fuel) x = run P fuel y' := by
  rw [run_add, h.law, PMF.pure_bind]

theorem bill : DenomRAM.Billed P x y' (k+ticks m n) :=
  QueryRAM.billed h.path linked_clean h.grid.liveIn h.site h.law h.rows.live

theorem fuel : k+ticks m n ≤ linkedTicks m n w := by
  rw [linkedTicks, rate]
  exact Nat.add_le_add_right (h.grid.fuel.trans (BasisGrid.ticks_bound ..)) _

theorem time : y'.time ≤ x.time + linkedTime m n w a.free.size x.pc.size := by
  have last := h.rows.polynomial
  rw [h.grid.pc] at last
  rw [linkedTime, ← Nat.add_assoc]
  exact last.trans (Nat.add_le_add h.grid.polynomial (linked_cost h.grid.start.bound))

theorem resident : Resident c (cvpBits B t).length a X y D A w x.mem y'.mem :=
  h.rows.result.frame.resident h.grid.start.layout h.grid.result

theorem table : GridRAM.Result A (fieldBase a m n+2) (gridBase a m n) y'.mem :=
  h.rows.result.grid h.grid.start.layout h.grid.result

theorem payload : BasisGrid.Payload B t a X U y'.mem :=
  h.rows.result.frame.payload h.grid.start.layout h.before

theorem library :
    Runs (linkedWindow a m n w) linkedText x.mem (k+ticks m n)
      (linkedWrites a m n (Grid.entryBits A)) (fun z =>
        z = y'.mem ∧ BasisGrid.Payload B t a X U z ∧
        Resident c (cvpBits B t).length a X y D A w x.mem z ∧
        GridRAM.Result A (fieldBase a m n+2) (gridBase a m n) z ∧
        Result (frontier a m n (Grid.entryBits A)) w A t mid.mem z) :=
  h.path.runs ⟨rfl,h.payload,h.resident,h.table,h.rows.result⟩

theorem payload_at (before : ∀ j ≤ k, ∀ q ∈ (run P j x).support, BasisGrid.Payload B t a X U q.mem)
    (hi : i ≤ k+ticks m n) (hq : q ∈ (run P i x).support) : BasisGrid.Payload B t a X U q.mem := by
  by_cases small : i ≤ k
  · exact before i small q hq
  have rep : i = k+(i-k) := (Nat.add_sub_of_le (by omega)).symm
  rw [rep, h.grid.resume] at hq
  exact (h.rows.prefix_at (by omega) hq).2.1.payload h.grid.start.layout h.before

end Linked

#print axioms linkedText
#print axioms linked
#print axioms linkedTicks
#print axioms linkedTime
#print axioms linked_clean
#print axioms after_grid
#print axioms Linked.library
#print axioms Linked.time
#print axioms Linked.bill
#print axioms Linked.payload_at

end CVPRelease.CanonRows
