import ExactCVP.ReleaseRecoverRowsHandoff

/-! # Physical joint execution and observation

The pair labelling each exit retains the original search result. Both
components can also be observed directly from memory. The decoder charge
uses the actual return PC of the one placed search image.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open FullTile (Locations)
open LinftySVP.Algorithm (Program State Memory WellFormed run)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)

variable {a b c n q d w v B N K : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {D : Arrays n a b q} {L : Bases} {l : Locations}
  {C : Twice.Cleared d n} {s t : State} {H Z : Program} {T : ℕ → ℕ}
  {x : Exit (TripleIndex a b c)}
open CVP.Parameters (Schedule block Fits)
variable {plan : Schedule} {ρ δ : ℝ}

abbrev Answer (a b c n : ℕ) := TripleIndex a b c × Coeff n

def answer (R : Twice.Tables n a b c) (h : Coeff n) (p : TripleIndex a b c) :
    Answer a b c n := (p,R.decode h p)

def observe (L : Bases) (n : ℕ) (m : Memory) : (ℕ × ℕ × ℕ) × Coeff n :=
  (Rectangle.read m,read L n m)

def totalTicks (plan : Schedule) (K v n d B pc len a b c : ℕ) :=
  Rectangle.ticks plan K v n d B pc len a b c + ticks n

def totalTime (plan : Schedule) (K v n d B pc : ℕ) (Z : Program)
    (a b c : ℕ) (l : Locations) (q w : ℕ) :=
  Rectangle.price plan K v n d B pc Z a b c l + (budget n l.pad q c w (entry pc Z)).time

/-- A launch starts with the original search input and the resident metadata.
There is no premise on a return triple or any decoder scratch register. -/
structure Start (l : Locations) (v B : ℕ) (C : Twice.Cleared d n) (L : Bases)
    (w : ℕ) (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Coeff n) (s : State) : Prop where
  search : Rectangle.Start l (R.input C h) (2^block n) v B s
  ready : Ready L l.pad w D R h s.mem
  sep : Protected l L n a b c d

structure Complete (H Z : Program) (T : ℕ → ℕ) (plan : Schedule) (K : ℕ)
    (l : Locations) (v B : ℕ) (C : Twice.Cleared d n) (L : Bases) (w : ℕ)
    (D : Arrays n a b q) (R : Twice.Tables n a b c) (h : Coeff n) (s : State)
    (ν : PMF (Exit (Answer a b c n))) : Prop where
  physical : Segment H s (totalTicks plan K v n d B s.pc Z.length a b c) ν
  law : ν.map Exit.value =
    (((R.input C h).search (Nat.two_pow_pos (block n))).law Z T).map (answer R h)
  traced : ∃ μ, Rectangle.Complete H Z T plan K n v B l (R.input C h) s μ ∧
    ∀ y ∈ ν.support, ∃ x ∈ μ.support, Handoff H Z l (2^block n) v C L w D R h s x y.state ∧
      y.ticks = x.ticks + ticks n ∧ y.value = answer R h x.value
  paid : ∀ y ∈ ν.support,
    y.state.time ≤ s.time + totalTime plan K v n d B s.pc Z a b c l q w ∧
    y.state.peak ≤ s.peak + 2*(y.state.time - s.time)

variable {ν : PMF (Exit (Answer a b c n))}

/-- The same decoder runs for every support point, including all failures. -/
theorem postprocess {μ : PMF (Exit (TripleIndex a b c))}
    (init : Start l v B C L w D R h s)
    (search : Rectangle.Complete H Z T plan K n v B l (R.input C h) s μ)
    (site : Guest.Placed H (entry s.pc Z) (code (entry s.pc Z))) :
    ∃ ν, Complete H Z T plan K l v B C L w D R h s ν := by
  let cap := budget n l.pad q c w (entry s.pc Z)
  let post := fun x t (fee : Adaptive.Charge) =>
    Handoff H Z l (2^block n) v C L w D R h s x t ∧ fee.ticks = ticks n
  have step (x) (hx : x ∈ μ.support) :
      ∃ t fee, Adaptive.Move H (writes L n) cap x.state t fee ∧ post x t fee := by
    have r := (search.valid x hx).1
    obtain ⟨t,e⟩ := handoff init.ready init.sep r site
    have paid := e.decoded.paid
    rw [r.pc] at paid
    exact ⟨t,_,paid,e,rfl⟩
  obtain ⟨ν,seg,law,valid⟩ := Flow.postprocess search.physical (answer R h) post step
  rw [search.law] at law
  refine ⟨ν,seg,law,⟨μ,search,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx,fee,_,⟨e,eq⟩,fuel,val⟩ := valid y hy
    exact ⟨x,hx,e,by rw [fuel,eq],val⟩
  · intro y hy
    have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed
      H _ s y.state init.search.well (seg.physical y hy)
    obtain ⟨x,hx,fee,mv,_,_,_⟩ := valid y hy
    refine ⟨?_,peak⟩
    rw [mv.path.time]
    exact (Nat.add_le_add (search.valid x hx).2.1 mv.bound.2).trans_eq (Nat.add_assoc ..)

theorem execute_cleared (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (init : Start l v B C L w D R h s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ ν, Complete H Z T plan K l v B C L w D R h s ν := by
  unfold program at here
  obtain ⟨_,search⟩ := Rectangle.execute fit calls rate init.search (Compile.placed_left here)
  exact postprocess init search (Compile.placed_right here)

theorem Complete.valid (e : Complete H Z T plan K l v B C L w D R h s ν)
    (y) (hy : y ∈ ν.support) :
    ∃ x, Handoff H Z l (2^block n) v C L w D R h s x y.state ∧
      y.ticks = x.ticks + ticks n ∧ y.value = answer R h x.value := by
  obtain ⟨_,_,ok⟩ := e.traced
  obtain ⟨x,_,hx⟩ := ok y hy
  exact ⟨x,hx⟩

theorem Complete.stored (e : Complete H Z T plan K l v B C L w D R h s ν)
    (y) (hy : y ∈ ν.support) :
    observe L n y.state.mem = (Rectangle.indices y.value.1,y.value.2) := by
  obtain ⟨x,ok,_,eq⟩ := e.valid y hy
  have sel := ok.decoded.result.selected
  rw [eq]
  exact Prod.ext (by simp only [observe,Rectangle.read,sel.x,sel.y,sel.z,Int.toNat_natCast,
    answer,Rectangle.indices]) ok.decoded.result.words

theorem Complete.observed (e : Complete H Z T plan K l v B C L w D R h s ν) :
    ν.map (fun y => observe L n y.state.mem) =
      (((R.input C h).search (Nat.two_pow_pos (block n))).law Z T).map
        (fun p => (Rectangle.indices p,R.decode h p)) := by
  let f := fun z : Answer a b c n => (Rectangle.indices z.1,z.2)
  have eq := congrArg (fun μ => PMF.map f μ) e.law
  simp only [PMF.map_comp] at eq
  exact (Repeat.map_on (fun y hy => e.stored y hy)).trans eq

#print axioms answer
#print axioms postprocess
#print axioms execute_cleared
#print axioms Complete.observed

end CVPRelease.RecoverRows
