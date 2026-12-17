import ExactCVP.ReleaseDockHead

/-! # Boundary executions at the live handoff -/

namespace CVPRelease.Dock.Boundary

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ShiftBlock.Boundary (constant ab bc ca blank mixed_peak)

/-- The three signed singleton entries occupy the last three cells below
the clean interval. All other low words apart from the descriptors are old. -/
def word (old : ℤ) (i : ℕ) : ℤ :=
  if i = 210 then 1 else if i = 212 then 261 else if i = 254 then 258 else
  if i = 258 then -9 else if i = 259 then 7 else if i = 260 then -4 else old

noncomputable def memory (old : ℤ) : Memory :=
  Finsupp.onFinset (Finset.range 261) (fun i => if i < 261 then word old i else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra bad; simp [bad] at hi)

/-- In particular the recorded peak need not cover even the three descriptors. -/
noncomputable def start (old : ℤ) : State :=
  { init (memory old) with pc := 3, time := 117, peak := 0 }

def host (Z : Program) : Program :=
  [.halt, .halt, .halt] ++ (code 3 ++ Cycle.code 265 Z) ++ [.halt]

theorem dirty (old : ℤ) :
    let s := start old
    s.peak = 0 ∧ s.mem 20 = old ∧ s.mem 35 = old ∧ s.mem 200 = old ∧ s.mem 204 = old ∧
    s.mem 211 = old ∧ s.mem 213 = old ∧ s.mem 220 = old ∧ s.mem 240 = old ∧
    s.mem 249 = old ∧ s.mem 256 = old ∧ Guest.Clean 261 s.mem := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  change (if i < 261 then word old i else 0) = 0
  exact ite_eq_right (by omega)

theorem fixture (old : ℤ) :
    Resident 258 261 4 (constant 1 (-9)) (constant 1 7) (constant 1 (-4)) (start old).mem := by
  have clean : Guest.Clean 261 (start old).mem := by
    intro i hi
    change (if i < 261 then word old i else 0) = 0
    exact ite_eq_right (by omega)
  refine resident (by decide) le_rfl le_rfl rfl rfl rfl ?_ ?_ ?_ ?_ clean
  · refine ⟨?_,?_,?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl
  · intro _ _; change bits (-9 : ℤ) ≤ 4; decide
  · intro _ _; change bits (7 : ℤ) ≤ 4; decide
  · intro _ _; change bits (-4 : ℤ) ≤ 4; decide

/-- The next instruction targets 243 and has not run. The bank address
is determined by the minimum nonzero height and a 14-bit multiplier. -/
theorem singleton (old : ℤ) (Z : Program) :
    ∃ t k, Return (host Z) (start old) t k 258 261 4
        (constant 1 (-9)) (constant 1 7) (constant 1 (-4)) ∧
      t.pc = 265 ∧ t.halted = false ∧ WellFormed t ∧
      Guest.Placed (host Z) t.pc (Cycle.code t.pc Z) ∧
      (host Z)[t.pc]? = some (.const 243 0) ∧ t.mem 243 = old ∧ t.mem 219 = old ∧
      t.mem 258 = -9 ∧ t.mem 259 = 7 ∧ t.mem 260 = -4 ∧
      t.mem 261 = 0 ∧ t.mem 262 = 0 ∧ t.mem 263 = 0 ∧
      t.mem 240 = 1 ∧ t.mem 211 = 2 ∧ t.mem 249 = 14 ∧ t.mem 213 = 264 ∧
      t.mem 204 = 277 ∧ t.mem 200 = 277 ∧ t.mem 220 = 4322 ∧ Guest.Clean 264 t.mem := by
  have here : Guest.Placed (host Z) (start old).pc
      (code (start old).pc ++ Cycle.code ((start old).pc+262) Z) :=
    placed_between [.halt,.halt,.halt] (code 3 ++ Cycle.code 265 Z) [.halt]
  obtain ⟨t,k,r,pl⟩ := at_cycle (fixture old) rfl here
  obtain ⟨fetch,target,save⟩ := r.unspent pl
  have result := r.result
  have out := result.shifted
  have side := out.outputs
  have ptr := result.pointers
  have heightOne : height (encode (constant 1 (-9)) (constant 1 7) (constant 1 (-4))) = 1 := by
    rw [height, ShiftBlock.singleton_highest]
    rfl
  rw [heightOne] at ptr side
  obtain ⟨x,y,z⟩ := ShiftBlock.singleton_zero (constant 1 (-9)) (constant 1 7) (constant 1 (-4)) 0 0
  refine ⟨t,k,r,r.next,r.live,r.well,pl,fetch,target,save,
    out.source.1 0 0, out.source.2.1 0 0, out.source.2.2 0 0, ?_,?_,?_,
    side.height,side.side,side.mult,ptr.fields,ptr.header,ptr.tape,ptr.guest,result.unused⟩
  · simpa [x] using out.encoded.1 0 0
  · simpa [y] using out.encoded.2.1 0 0
  · simpa [z] using out.encoded.2.2 0 0

/-- Width zero, with arbitrary placement and an arbitrarily large gap.
No cell other than the three descriptors is initialized to a nonzero value. -/
noncomputable def empty (base pc : ℕ) : State :=
  { init ((((0 : Memory).update 210 2).update 254 258).update 212 base) with pc := pc }

theorem empty_input {base : ℕ} (high : 270 ≤ base) (pc : ℕ) :
    Resident 258 base 0 blank blank blank (empty base pc).mem := by
  have fit : Edge.FitsTable 0 blank := fun _ _ => le_rfl
  have zeros (i : ℕ) (hi : 258 ≤ i) : (empty base pc).mem i = 0 := by
    simp [empty, init, FasterSVP.RAM.init, Finsupp.update_apply,
      show i ≠ 210 by omega, show i ≠ 254 by omega, show i ≠ 212 by omega]
  refine resident (by decide) le_rfl high ?_ ?_ ?_ ?_ fit fit fit
    (fun i hi => zeros i (by omega))
  · simp [empty, init, FasterSVP.RAM.init, Finsupp.update_apply]
  · simp [empty, init, FasterSVP.RAM.init, Finsupp.update_apply]
  · simp [empty, init, FasterSVP.RAM.init, Finsupp.update_apply]
  · refine ⟨?_,?_,?_⟩ <;> intro i j <;> apply zeros <;> omega

theorem zero_width (before after : Program) {base : ℕ} (high : 270 ≤ base) :
    let s := empty base before.length
    let H := before ++ code before.length ++ after
    ∃ t k, Return H s t k 258 base 0 blank blank blank ∧ H[t.pc]? = after[0]? ∧
      t.mem 240 = 3 ∧ t.mem 211 = 4 ∧ t.mem 249 = 26 ∧
      t.mem 213 = ((base+12 : ℕ) : ℤ) ∧ t.mem 204 = ((base+61 : ℕ) : ℤ) ∧
      t.mem 200 = ((base+61 : ℕ) : ℤ) ∧ t.mem 220 = ((base+28214 : ℕ) : ℤ) := by
  intro s H
  obtain ⟨t,k,r,next⟩ := embedded before after rfl (empty_input high before.length) rfl
  have out := r.result.shifted.outputs
  have ptr := r.result.pointers
  have ht : height (encode blank blank blank) = 3 := by decide
  rw [ht] at ptr out
  obtain ⟨d,q,b⟩ := relocate base 0 2 3
  rw [Nat.add_zero] at d q b
  exact ⟨t,k,r,next,out.height,out.side,out.mult,ptr.fields.trans (congrArg Nat.cast d),
    ptr.header.trans (congrArg Nat.cast q), ptr.tape.trans (congrArg Nat.cast q),
    ptr.guest.trans (congrArg Nat.cast b)⟩

/-- Tied signed minima, with the padded side driven by the height.
The physical count in 249 is 40 and the field count is 193. -/
theorem mixed {m : Memory} (regs : ShiftBlock.Registers 258 270 2 m)
    (signed : BlockABI.SignedAt m 258 ab bc ca) (clean : Guest.Clean 270 m) :
    Runs (window 270 2 3) text m (ticks 2 3) (writes 270 2) (fun u =>
      Ready 258 270 3 ab bc ca u ∧ u 35 = 104 ∧ u 240 = 7 ∧ u 211 = 8 ∧
      u 249 = 40 ∧ u 213 = 282 ∧ u 204 = 475 ∧ u 200 = 475 ∧ u 220 = 170742) := by
  have a : Resident 258 270 3 ab bc ca m := by
    refine resident (by decide) le_rfl le_rfl regs.dim regs.srcPtr regs.basePtr signed
      ?_ ?_ ?_ clean
    all_goals intro i j; fin_cases i <;> fin_cases j <;> decide
  apply (runs a).result
  intro u _ res
  have ht : height (encode ab bc ca) = 7 := by rw [height, mixed_peak]; decide
  have out := res.shifted.outputs
  have ptr := res.pointers
  rw [ht] at out ptr
  exact ⟨res, res.shifted.peak.trans (congrArg Nat.cast mixed_peak), out.height, out.side,
    out.mult, ptr.fields, ptr.header, ptr.tape, ptr.guest⟩

#print axioms host
#print axioms dirty
#print axioms fixture
#print axioms singleton
#print axioms zero_width
#print axioms mixed

end CVPRelease.Dock.Boundary
