import ExactCVP.ReleaseListMeterTerminal

/-! # Boundary tests for the two-column programs and the binary meters -/

namespace CVPRelease.ListMeter.Boundary

open LinftySVP.Algorithm (Memory Program State bits)
open RootReturn (Data)
open ListSpine (desc seed variance pick firstFee exitFee ceiling Entry Ready)
open WindowStep (testA test_full test_lengths testData)
open Spec (Coeff)
open DownStart.Tests (largePair large_value cacheBase)

theorem lengths (pc : ℕ) :
    RootReturn.save.length = 46 ∧ (DownStart.program (pc+46)).length = 239 ∧
    (ListSpine.descend pc).length = 285 ∧ (AuxRequest.program (pc+285)).length = 5152 ∧
    (DownStart.exitProgram (pc+5437)).length = 22 ∧ (ListSpine.program pc).length = 5459 :=
  ⟨RootReturn.lengths.1,DownStart.program_length _,ListSpine.descend_length _,
    AuxRequest.program_length _,DownStart.exit_length _,ListSpine.length _⟩

/-- Include a negative unreduced margin, a nonminimal positive seed
and any number of old movement rows. Only the input memory is specified. -/
def sample (t : Fin 2 → ℚ) (us : List (Coeff 2)) (x y : ℕ) : Data 2 2 :=
  ⟨testA,t,us,0,0,0,0,0,0,x,y,-18,6⟩

theorem packed_addresses (t : Fin 2 → ℚ) (us : List (Coeff 2)) (x y : ℕ) :
    let d := sample t us x y
    (compact d).fields = 282 ∧ (compact d).moves = 298 ∧
    cursor d = 298 + us.length*2 ∧ margin (compact d) = -3 := by
  intro d
  have len : (Spec.basisFields d.A).length = 10 := Wire.basisFields_length _
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [compact,len]
    rfl
  · simp only [cursor,compact,len]
    rfl
  · change ((-18 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) = -3
    norm_num

/-- An actual run at a caller-selected location. The loop consumes 994
steps within its 239-instruction image. The save, reversal and return
consume 46, 37 and 22 steps respectively, with no auxiliary invocation. -/
theorem immediate (t : Fin 2 → ℚ) (us : List (Coeff 2)) (dirty : Memory)
    (before after : Program) (clock peak : ℕ) :
    let d := sample t us 36893488147419103232 2
    let D := compact d
    let H := cursor d
    let P := before ++ ListSpine.program before.length ++ after
    let b := inputWidth D H 265 271 before.length 0
    let R := RiseLoop.cost (desc D H 265 271) AuxRequest.body 0 (before.length+285)
    ceiling D H 265 271 0 = H+20 ∧
    ListSpine.price D H 265 271 0 0 before.length ≤ Unit b + R ∧
    ∃ s z xs, s.pc = before.length ∧ s.time = clock ∧ s.peak = peak ∧
      s.mem 148 = dirty 148 ∧ s.mem 217 = dirty 217 ∧ Entry D H 265 271 s ∧
      LinftySVP.Algorithm.run P 1099 s = PMF.pure z ∧
      z.pc = before.length+5459 ∧ FlagImage.Local P s z (Unit b + R) ∧
      xs.length = 1 ∧ Ready D H 265 271 0 s xs z ∧ z.mem 257 = dirty 257 := by
  intro d D H P b R
  have val : variance D = 18446744073709551616 := large_value
  have cut : (pick D).cut.val = 2 := by
    change (Projector.step testA (variance D) 2).cut.val = 2
    rw [val,← SpineLaw.initial_step,test_lengths]
    decide
  obtain ⟨s,pc,time,level,ptr,_,old,gap,entry⟩ := fixture d test_full (by decide)
    (by change 15*0 ≤ 2; decide)
    (by change 0 < 36893488147419103232 ∧ 0 < 2; decide)
    (by change (0 : ℤ) < 6; decide) before.length clock peak dirty
  have here : Guest.Placed P s.pc (ListSpine.program s.pc) := by
    rw [pc]
    exact PublicCopy.placed_append before after ListSpine.program
  have h : Bounds D H 265 271 s.pc 0 b := by
    rw [pc]
    exact input_bounds (D:=D) test_full H 265 271 before.length 0
  have test := full_cut (D:=D) (H:=H) (a:=271) entry h here cut
  have fuel : DownStart.fuel (CVPBase.gsLengthSq D.A) (variance D)
      (LevelReuse.prepare D.A D.t) (seed D) = 994 := by
    change DownStart.fuel (CVPBase.gsLengthSq testA) (variance D) _ largePair = _
    rw [test_lengths,val]
    exact DownStart.Tests.single_fuel _
  dsimp only at test
  rw [fuel,pc] at test
  obtain ⟨price,z,xs,go,loc,paid,count,ready,keep⟩ := test
  exact ⟨(singleton cut ..).2,price,s,z,xs,pc,time,level,ptr,old,entry,
    go,loc,paid,count,ready,keep.trans gap⟩

/-- The largest possible frame count is attained after a zero first cut.
All three six-word records are needed even at zero reverse growth. -/
theorem longest (t : Fin 2 → ℚ) (us : List (Coeff 2)) (H g a grow pc : ℕ) :
    let D := compact (sample t us 3 55340232221128654848)
    (pick D).cut.val = 0 ∧ (desc D H g a).frames.length = 3 ∧
    ceiling D H g a grow - H = excess 2 grow ∧
    (ceiling D H g a grow).size ≤ ceilingBits H.size 2 grow.size ∧
    firstFee D H a pc + exitFee D H g a (ceiling D H g a grow) (pc+5437) ≤
      Unit (inputWidth D H g a pc grow) := by
  intro D
  have val : variance D = SpineRAM.small := by
    change ((3 : ℤ) : ℚ) / ((55340232221128654848 : ℤ) : ℚ) = _
    rw [SpineRAM.small,Pick.fraction_eq _ _ (by decide)]
    norm_num
  have len : (desc D H g a).frames.length = 3 := by
    change (Spine.plan (CVPBase.gsLengthSq testA) (variance D) 2).length = 3
    rw [test_lengths,val,SpineRAM.three_plan]
    rfl
  refine ⟨?_,len,?_,ceiling_size D g a le_rfl (by decide) le_rfl,
    (input_bounds (D:=D) test_full ..).fees_le test_full⟩
  · unfold pick
    rw [val]
    exact RiseLoop.cut_zero
  · rw [(ceiling_excess ..).1,len]
    rfl

/-- Exponential movement counts and addresses have linear binary widths.
The common factor in the seed remains visible after decoding to one. -/
theorem powers (p k : ℕ) (t : Fin 2 → ℚ) :
    let D := { sample t (List.replicate (2^k) 0) (2^p) (2^p) with moves := 2^p }
    D.moves.size = p+1 ∧ D.us.length.size = k+1 ∧
    bits (seed D).num = p+1 ∧ bits (seed D).den = p+1 ∧ variance D = 1 ∧
    p+1 ≤ D.width ∧ k+1 ≤ D.width := by
  intro D
  have ptr : D.moves.size = p+1 := Nat.size_pow
  have count : D.us.length.size = k+1 := by
    change (List.replicate (2^k) (0 : Coeff 2)).length.size = _
    rw [List.length_replicate,Nat.size_pow]
  refine ⟨ptr,count,ptr,ptr,?_,?_⟩
  · change (((2^p : ℕ) : ℤ) : ℚ) / (((2^p : ℕ) : ℤ) : ℚ) = 1
    exact div_self (by positivity)
  · rw [descriptor_sum,ptr,count]
    omega

/-- The physical entry excludes zero rank. The space formula covers it
without an auxiliary visit, even for a nonzero growth parameter. -/
theorem zero_rank {m : ℕ} (D : Data m 0) (H g a grow : ℕ) (s : State) :
    ¬ Entry D H g a s ∧ ceiling D H g a grow = H+20 := by
  have len := (desc D H g a).length
  refine ⟨fun e => (Nat.lt_irrefl 0) e.positive,?_⟩
  rw [ceiling_eq,Nat.zero_mul]
  omega

#print axioms lengths
#print axioms packed_addresses
#print axioms immediate
#print axioms longest
#print axioms powers
#print axioms zero_rank

end CVPRelease.ListMeter.Boundary
