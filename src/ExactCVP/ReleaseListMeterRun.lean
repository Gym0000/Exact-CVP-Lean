import ExactCVP.ReleaseListMeterFees

/-! # Paying the existing ListSpine program at an arbitrary placement -/

namespace CVPRelease.ListMeter

open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Cost HasRate)
open RootReturn (Data)
open ListSpine (Entry desc price variance Ready law)
open FlagImage (Stage)

variable {m n H g a pc grow b slot rise : ℕ} {D : Data m n} {s : State} {P : Program}

/-- The caller's only additional price allowance is for the traversal. -/
def full (b rise : ℕ) := Unit b + rise

theorem full_rate {f R : Cost} {ρ : ℝ} (hf : HasRate f 0) (hr : HasRate R ρ)
    (pos : 0 ≤ ρ) : HasRate (fun n L => full (f n L) (R n L)) ρ :=
  ((Unit_rate hf).raise pos).add hr

theorem price_eq (D : Data m n) (H g a slot grow pc : ℕ) :
    price D H g a slot grow pc = fees D H g a grow pc +
      RiseLoop.cost (desc D H g a) AuxRequest.body slot (pc+285) := by
  rw [price, fees, add_right_comm]

theorem Bounds.price_le (h : Bounds D H g a pc grow b)
    (ind : LinearIndependent ℚ D.A.col)
    (allow : RiseLoop.cost (desc D H g a) AuxRequest.body slot (pc+285) ≤ rise) :
    price D H g a slot grow pc ≤ full b rise := by
  rw [price_eq]
  exact Nat.add_le_add (h.fees_le ind) allow

theorem price_le (entry : Entry D H g a s) (h : Bounds D H g a s.pc grow b)
    (allow : RiseLoop.cost (desc D H g a) AuxRequest.body slot (s.pc+285) ≤ rise) :
    price D H g a slot grow s.pc ≤ Unit b + rise :=
  h.price_le entry.full allow

/-- The same exit distribution supports the larger fuel bound and the
larger time bound. The machine can continue with all unspent fuel. -/
theorem run_at (move : AuxRequest.Positioned) (entry : Entry D H g a s)
    (budget : ListSpine.Budget D H g a slot grow P s)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc))
    {limit : ℕ} (le : price D H g a slot grow s.pc ≤ limit) :
    ∃ μ, Stage P s limit (law D)
        (fun xs z => z.pc = s.pc+5459 ∧ Ready D H g a grow s xs z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D ∧
      ∀ N ≥ limit, LinftySVP.Algorithm.run P N s =
        μ.bind fun e => LinftySVP.Algorithm.run P (N-e.ticks) e.state := by
  obtain ⟨μ,path,read⟩ := ListSpine.run move entry budget site
  have seg := path.segment.weaken le
  refine ⟨μ,⟨seg,path.law,?_⟩,read,seg.resume⟩
  intro e he
  obtain ⟨ready,paid⟩ := path.post e he
  exact ⟨ready,paid.trans (Nat.add_le_add_left le _)⟩

/-- The execution premises are precisely those of the linked list spine.
The price calculation does not require a bound on any individual step. -/
theorem run (move : AuxRequest.Positioned) (entry : Entry D H g a s)
    (budget : ListSpine.Budget D H g a slot grow P s)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc))
    (h : Bounds D H g a s.pc grow b)
    (allow : RiseLoop.cost (desc D H g a) AuxRequest.body slot (s.pc+285) ≤ rise) :
    ∃ μ, Stage P s (Unit b + rise) (law D)
        (fun xs z => z.pc = s.pc+5459 ∧ Ready D H g a grow s xs z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D ∧
      ∀ N ≥ Unit b + rise, LinftySVP.Algorithm.run P N s =
        μ.bind fun e => LinftySVP.Algorithm.run P (N-e.ticks) e.state :=
  run_at move entry budget site (price_le entry h allow)

/-- A family of concrete prices. Placements, rank-dependent dimensions
and slot fees are free to vary with both indices. -/
theorem family_rate {M : ℕ → ℕ → ℕ} (data : ∀ n L, Data (M n L) n)
    (H g a slot grow pc : Cost) {f R : Cost} {ρ : ℝ}
    (hf : HasRate f 0) (hr : HasRate R ρ) (pos : 0 ≤ ρ)
    (ind : ∀ n L, LinearIndependent ℚ (data n L).A.col)
    (fit : ∀ n L, Bounds (data n L) (H n L) (g n L) (a n L) (pc n L) (grow n L) (f n L))
    (allow : ∀ n L, RiseLoop.cost (desc (data n L) (H n L) (g n L) (a n L))
      AuxRequest.body (slot n L) (pc n L+285) ≤ R n L) :
    HasRate (fun n L => fees (data n L) (H n L) (g n L) (a n L) (grow n L) (pc n L)) 0 ∧
    HasRate (fun n L => price (data n L) (H n L) (g n L) (a n L)
      (slot n L) (grow n L) (pc n L)) ρ :=
  ⟨(Unit_rate hf).mono (fun n L => (fit n L).fees_le (ind n L)),
    (full_rate hf hr pos).mono (fun n L => (fit n L).price_le (ind n L) (allow n L))⟩

#print axioms ListSpine.program
#print axioms ListSpine.run
#print axioms price_eq
#print axioms Bounds.price_le
#print axioms price_le
#print axioms full_rate
#print axioms run_at
#print axioms run
#print axioms family_rate

end CVPRelease.ListMeter
