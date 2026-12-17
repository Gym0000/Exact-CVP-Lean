import ExactCVP.ReleaseEndLeafPlaced

/-! # Exact clocks, peak and control flow before the consumer -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm (Instr step run_one run_add step_halt)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {P C : Program} {s v u : State} {W : Window} {t : Text} {E : Finset ℕ}
    {count limit price j : ℕ}

/-- The short host is a proof device for local width and price estimates.
It places exactly the same instructions at exactly the same PC. -/
def shortHost (pc : ℕ) (C : Program) : Program := List.replicate pc .halt ++ C

theorem short_at (pc : ℕ) (C : Program) : At (shortHost pc C) pc C := by
  intro i _
  simp [shortHost,List.getElem?_append_right]

/-- Each supported prefix up to return agrees with the short host. The
proof works for randomized code as well as deterministic fragments. -/
theorem local_control (atPC : At P s.pc C)
    (live : ∀ i ≤ count, ∀ x ∈ (run (shortHost s.pc C) i s).support, x.halted = false) :
    (∀ i ≤ count, run P i s = run (shortHost s.pc C) i s) ∧
    ∀ i < count, ∀ x ∈ (run P i s).support,
      s.pc ≤ x.pc ∧ x.pc < s.pc+C.length ∧ P[x.pc]? = (shortHost s.pc C)[x.pc]? := by
  let Q := shortHost s.pc C
  have inside (i : ℕ) (hi : i < count) (x : State) (hx : x ∈ (run Q i s).support) :
      s.pc ≤ x.pc ∧ x.pc < s.pc+C.length ∧ P[x.pc]? = Q[x.pc]? := by
    obtain ⟨y,hy⟩ := (step Q x).support_nonempty
    have active := live i hi.le x hx
    have next : y.halted = false := by
      apply live (i+1) hi
      rw [run_add,PMF.mem_support_bind_iff]
      exact ⟨x,hx,by rwa [run_one]⟩
    have lo : s.pc ≤ x.pc := by
      by_contra! lt
      have stop : Q[x.pc]? = some .halt := by
        simp [Q,shortHost,List.getElem?_append_left,lt]
      rw [step_halt _ _ active stop] at hy
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
      cases next
    have top : x.pc < s.pc+C.length := by
      by_contra! ge
      have none : Q[x.pc]? = none := List.getElem?_eq_none (by simpa [Q,shortHost] using ge)
      simp only [FasterSVP.RAM.step,active,Bool.false_eq_true,ite_false,none] at hy
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
      cases next
    have idx : x.pc-s.pc < C.length := by omega
    have agree := (atPC _ idx).trans ((short_at s.pc C) _ idx).symm
    rw [Nat.add_sub_of_le lo] at agree
    exact ⟨lo,top,agree⟩
  have same (i : ℕ) (hi : i ≤ count) : run P i s = run Q i s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_add,run_add,ih (by omega)]
      apply Flow.bind_on
      intro x hx
      have get := (inside i hi x hx).2.2
      simp only [run_one,FasterSVP.RAM.step,get]
  exact ⟨same,fun i hi x hx => inside i hi x ((same i hi.le) ▸ hx)⟩

theorem first_return (pay : PickRow.Charged W P t s v count limit price E)
    (hj : j < count) (hu : u ∈ (run P j s).support) :
    s.pc ≤ u.pc ∧ u.pc < v.pc := by
  have short := pay.placed _ (short_at _ _) _ le_rfl
  have loc := local_control (count := count) pay.atPC
    (fun _ hi _ h => MatVec.live_prefix short.run pay.live hi h)
  have bounds := loc.2 j hj u hu
  rw [pay.pc]
  rw [LinftySVP.Algorithm.Structured.fragment_length] at bounds
  exact ⟨bounds.1,bounds.2.1⟩

/-- The recorded peak is exactly the maximum after the executed updates
and the incoming peak. This holds even for an initially understated peak. -/
theorem exact_meters (pay : PickRow.Charged W P t s v count limit price E) :
    ∃ q op, GaussRAM.PriceTrace P s v count q op ∧
      ∀ j ≤ count,
        (q j).time = s.time + ∑ i ∈ Finset.range j, instructionCost (q i).mem (op i) ∧
        (q j).peak = max s.peak ((Finset.range j).sup fun i => space (q (i+1)).mem) := by
  obtain ⟨q,op,tr,_⟩ := pay.trace
  refine ⟨q,op,tr,?_⟩
  intro j hj
  induction j with
  | zero => simp [tr.start]
  | succ j ih =>
    obtain ⟨time,peak⟩ := ih (by omega)
    constructor
    · rw [Finset.sum_range_succ,← Nat.add_assoc,← time,tr.next j hj]
      rfl
    · rw [Finset.range_add_one,Finset.sup_insert]
      change _ = max s.peak (max (space (q (j+1)).mem)
        ((Finset.range j).sup fun i => space (q (i+1)).mem))
      rw [max_comm (space _),← max_assoc,← peak,tr.next j hj]
      rfl

/-- Prefix time, peak, live state and frame are for the actual host,
without requiring an initial space invariant. -/
theorem prefix_safe (pay : PickRow.Charged W P t s v count limit price E) :
    TapeRAM.PrefixSafe P s count price E := by
  intro i hi x hx
  have next : v ∈ (run P (count-i) x).support := by
    obtain ⟨y,hy⟩ := (run P (count-i) x).support_nonempty
    have done : y ∈ (run P count s).support := by
      rw [← Nat.add_sub_of_le hi,run_add,PMF.mem_support_bind_iff]
      exact ⟨x,hx,hy⟩
    rw [pay.returned,PMF.mem_support_pure_iff] at done
    exact done ▸ hy
  have time := (FasterSVP.RAM.run_time_mono _ _ _ _ next).trans pay.cost
  have grow := TapeRAM.run_growth hx
  have base : TapeRAM.baseline x ≤ TapeRAM.baseline s + 2*price := by omega
  exact ⟨MatVec.live_prefix pay.returned pay.live hi hx,pay.during hi hx,time,
    (le_max_left ..).trans base,(le_max_right ..).trans base⟩

#print axioms local_control
#print axioms first_return
#print axioms exact_meters
#print axioms prefix_safe

end CVPRelease.EndLeaf
