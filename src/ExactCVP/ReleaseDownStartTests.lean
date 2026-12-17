import ExactCVP.ReleaseDownStartFixture

/-! # Placed endpoint tests and signed loads with dirty registers -/

namespace CVPRelease.DownStart

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)
open Spine (plan)
open SpineRAM (top)
open FlagImage (Local)

variable {m n a d g L j : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {entry mid z : State} {P : Program}

namespace Tests
open WindowStep (testX testY testA testC testData test_full test_lengths test_rep)
open SpineRAM (seed small front pivot bottom record)

def largePair : Fraction := ⟨36893488147419103232,2⟩

theorem large_value : SpineRise.ratio largePair = (18446744073709551616 : ℚ) := by
  norm_num [SpineRise.ratio,largePair]

theorem single_fuel (C : Cache 2) :
    fuel testData 18446744073709551616 C largePair = 994 := by
  let f := Spine.call testData 0 18446744073709551616 2
  have stop : f.result.variance = none := by unfold f;decide
  have amount : SpineRAM.selectFuel testData C f largePair = 956 := by
    change 1 + (WindowStep.fuel (Pick.suffixData testData 0) 18446744073709551616 2 +
      NextNorm.tailFuel C 0 largePair (Pick.suffixData testData 0) 18446744073709551616) = 956
    have full : ¬ WindowStep.cut (Pick.suffixData testData 0) 18446744073709551616 2 < 2-0 :=
      by decide
    rw [NextNorm.tailFuel,dite_eq_right full]
    decide
  rw [fuel,SpineRAM.fuel,SpineRAM.singleton_plan stop,SpineRAM.loopFuel_single,
    SpineRAM.roundFuel,SpineRAM.bodyFuel,SpineRAM.armFuel,stop,amount]
  decide

/-- One record on the canonical basis, for arbitrary spacing including
cursors of unbounded bit length. The old optional words survive exactly. -/
theorem immediate (hd : 296 ≤ d) (t : Fin 2 → ℚ) (dirty : Memory)
    (ds : List ℤ) (len : ds.length = 14) (before after : Program) :
    let P := host before after
    ∃ entry z : State, entry.pc = before.length ∧
      Original testA t 265 271 d largePair entry.mem ∧
      run P 994 entry = PMF.pure z ∧ z.pc = before.length+239 ∧ z.halted = false ∧
      Metadata 2 2 265 (Twice.inputDen testA t) d 271 z.mem ∧
      z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧ z.mem 257 = dirty 257 ∧
      WordsAt z.mem (d-14) ds ∧ WordsAt z.mem d [0,36893488147419103232,2,1,2,1] ∧
      z.mem 218 = 1 ∧ z.mem 217 = ((d+6 : ℕ) : ℤ) ∧
      ∀ q, Guest.Clean q z.mem ↔ d+6 ≤ q := by
  intro P
  have pos : 0 < SpineRise.ratio largePair := by rw [large_value];decide
  obtain ⟨entry,mid,z,pc,free,_,saved,h⟩ :=
    canonical test_full (by decide) hd pos t dirty ds len before after
  rw [test_lengths,large_value] at h
  have stop : (Spine.call testData 0 18446744073709551616 2).result.variance = none := by decide
  have eq : record (Spine.call testData 0 18446744073709551616 2) largePair =
      [0,36893488147419103232,2,1,2,1] := by decide
  obtain ⟨_,_,num,den,cnt,endAt,row⟩ := h.down.single stop
  have go := h.path
  rw [single_fuel] at go
  refine ⟨entry,z,pc,h.input,go,by rw [h.next,pc],h.down.awake,h.output.metadata,
    num.trans ((h.start.frame _ (by decide)).trans (free _ (by decide) (by decide))),
    den.trans ((h.start.frame _ (by decide)).trans (free _ (by decide) (by decide))),
    h.output.guard.trans (free _ (by decide) (by decide)),saved,eq ▸ row,cnt,endAt,?_⟩
  intro q
  rw [h.output.tight,SpineRAM.singleton_plan stop]
  rfl

/-- Zero first cut followed by two more rows, abutting the root and the
packed payload. Both the unreduced seed and the old frame word are checked. -/
theorem longest (dirty : Memory) (ds : List ℤ) (len : ds.length = 14) (after : Program) :
    let P := host (List.replicate 7 .halt) after
    ∃ entry mid z : State, entry.pc = 7 ∧ entry.mem 165 = dirty 165 ∧
      entry.mem 166 = dirty 166 ∧ entry.mem 217 = dirty 217 ∧
      Placed testX testY 3 265 271 296 testData small seed P entry mid z 246 ∧
      run P 2726 entry = PMF.pure z ∧ z.pc = 246 ∧ z.halted = false ∧
      WordsAt z.mem 282 ds ∧ z.mem 257 = dirty 257 ∧
      WordsAt z.mem 296 [0,-3,-55340232221128654848,1,0,0] ∧
      WordsAt z.mem 302 [0,1,64,1,1,0] ∧
      WordsAt z.mem 308 [1,18446744073709551616,1,1,1,1] ∧
      z.mem 217 = 314 ∧ z.mem 218 = 3 ∧
      Metadata 2 2 265 3 296 271 z.mem ∧ (∀ q, Guest.Clean q z.mem ↔ 314 ≤ q) := by
  intro P
  obtain ⟨u,x,saved,free⟩ := fixture testX testY test_rep.pos (by decide)
    (by decide : minimum 2 2 ≤ 296) seed dirty ds len
  let e : State := {LinftySVP.Algorithm.init u with pc := 7}
  have here : At P e.pc (program e.pc) := host_at (List.replicate 7 .halt) after
  obtain ⟨mid,z,h⟩ := placed (entry:=e) test_rep test_full (by decide : 0 < small)
    SpineRAM.seed_value x rfl here (by decide : 7+239 ≤ 246)
  rw [test_lengths] at h
  have go := h.path
  rw [fuel,show cache 3 testX testY = testC from rfl,SpineRAM.three_time] at go
  have rows := h.output.spine.rows
  rw [SpineRAM.three_plan] at rows
  rw [← SpineRAM.front_values.2.2,← SpineRAM.pivot_values.2.2,← SpineRAM.bottom_values.2.2]
  exact ⟨e,mid,z,rfl,free _ (by decide) (by decide),free _ (by decide) (by decide),
    free _ (by decide) (by decide),h,go,h.next,h.down.awake,
    h.output.saved.descriptor x.layout.high len saved,h.output.guard.trans
      (free _ (by decide) (by decide)),rows 0 (by decide),rows 1 (by decide),rows 2 (by decide),
    by rw [h.output.spine.cursor,SpineRAM.three_plan];rfl,
    by rw [h.output.spine.count,SpineRAM.three_plan];rfl,h.output.metadata,
    fun q => by rw [h.output.tight,SpineRAM.three_plan];rfl⟩

/-- The smallest permitted descriptor base. Stale 148 and 188, signed
fields and dirty low state cannot redirect the two loads. -/
theorem signed (dirty : Memory) (x y : ℤ) (before after : Program) :
    let P := before ++ (exitProgram before.length ++ after)
    ∃ entry z : State, entry.pc = before.length ∧ entry.mem 148 = dirty 148 ∧
      entry.mem 188 = dirty 188 ∧ entry.mem 272 = x ∧ entry.mem 273 = y ∧
      run P 22 entry = PMF.pure z ∧ z.mem 148 = 265 ∧ z.mem 142 = x ∧ z.mem 143 = y ∧
      z.mem 184 = dirty 166 ∧ z.mem 144 = dirty 173 ∧ z.mem 146 = dirty 164 ∧
      z.mem 145 = 4 ∧ z.mem 147 = 0 ∧ z.mem 257 = dirty 257 ∧
      (∀ r, 160 ≤ r → r ≤ 179 → z.mem r = dirty r) := by
  intro P
  let u := ((dirty.update 217 279).update 272 x).update 273 y
  let e : State := {LinftySVP.Algorithm.init u with pc := before.length}
  have here : At P e.pc (exitProgram e.pc) := by
    have site := (At.self (before ++ (exitProgram before.length ++ after))).right.left
    rw [Nat.zero_add] at site
    exact site
  have ptr : e.mem 217 = ((279 : ℕ) : ℤ) := by change u 217 = _; simp [u,Finsupp.update_apply]
  obtain ⟨_,_,z,h,go,_⟩ := signed_exit (by decide) ptr rfl here
  have same (r : ℕ) (hr : r ≠ 217 ∧ r ≠ 272 ∧ r ≠ 273) : e.mem r = dirty r := by
    change u r = _
    simp [u,Finsupp.update_apply,hr.1,hr.2.1,hr.2.2]
  have first : e.mem 272 = x := by change u 272 = _;simp [u,Finsupp.update_apply]
  have last : e.mem 273 = y := by change u 273 = _;simp [u]
  exact ⟨e,z,rfl,same _ (by decide),same _ (by decide),first,last,go,h.out.descriptor,
    h.out.split.trans first,h.out.cap.trans last,h.out.base.trans (same _ (by decide)),
    h.out.index.trans (same _ (by decide)),h.out.frontier.trans (same _ (by decide)),
    h.out.confidence,h.out.mode,(h.keep _ (by decide)).trans (same _ (by decide)),
    fun r l r' => (h.keep r (by omega)).trans (same r (by omega))⟩

#print axioms immediate
#print axioms longest
#print axioms signed
end Tests
end CVPRelease.DownStart
