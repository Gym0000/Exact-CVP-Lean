import ExactCVP.ReleaseRiseLoopDescent

/-! # Nonzero placement with dirty registers and an adjacent cache -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program Memory State run)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WindowStep (testA testC testData test_rep test_full test_lengths)
open SpineRAM (large small seed)
open PickScan (Fraction)

def fixtureInput (v : ℚ) (p : Fraction) : Input 2 2 :=
  ⟨testA, fun _ => -2,v,p,testC,257,3,274,263⟩

def host (body after : Program) : Program :=
  List.replicate 7 .halt ++ (joinedProgram body 7 ++ after)

/-- Only the jump targets in the body move. In this placement the relative
label three is the address of the back edge of a three-instruction body. -/
theorem linked (after : Program) :
    let body : Program := [.randBit 24,.jmpPos 24 3,.const 24 9]
    let P := host body after
    P[311]? = some (.jmpPos 218 313) ∧
    P[312]? = some (.jmpPos 164 317) ∧
    P[313]? = some (.randBit 24) ∧ P[314]? = some (.jmpPos 24 316) ∧
    P[315]? = some (.const 24 9) ∧ P[316]? = some (.jmpPos 164 241) := by
  intro body P
  have a : At P 7 (joinedProgram body 7) := (At.self P).right.left
  unfold joinedProgram at a
  have b := a.right
  rw [SpineRAM.program_length] at b
  have loc := sites b
  exact ⟨loc.test,loc.leave,loc.fetch 0 (by decide),loc.fetch 1 (by decide),
    loc.fetch 2 (by decide),loc.again⟩

/-- Six raw column and target words, then eleven cache words. The record
area starts at 274. Old register contents outside the inputs are arbitrary. -/
def cell (dirty : Memory) (i : ℕ) : ℤ :=
  if i = 160 ∨ i = 161 then 2 else if i = 162 then 257 else
  if i = 163 ∨ i = 257 then 3 else if i = 165 then 274 else if i = 166 then 263 else
  if i = 258 then 0 else if i = 259 then -21 else if i = 260 then 103079215104 else
  if i = 261 ∨ i = 262 then -6 else dirty i

noncomputable def initial (dirty : Memory) : Memory :=
  Finsupp.onFinset (Finset.range 274) (fun i => if i < 274 then cell dirty i else 0)
    (fun i h => Finset.mem_range.mpr (by split at h <;> simp_all))

theorem initial_old (dirty : Memory) (i : ℕ)
    (r : i = 164 ∨ i = 167 ∨ i = 168 ∨ 170 ≤ i ∧ i ≤ 179) : initial dirty i = dirty i := by
  simp only [initial,Finsupp.onFinset_apply,cell]
  split_ifs <;> omega

theorem fixture (body after : Program) (dirty : Memory)
    {v : ℚ} {p : Fraction} (pos : 0 < v) (val : (p.num : ℚ) / p.den = v) :
    let x := fixtureInput v p
    let P := host body after
    ∃ s entry, s.pc = 7 ∧ entry.pc = 237 ∧
      Descent x P s entry 237 ∧ Start x entry ∧ At P entry.pc (program body entry.pc) ∧
      (∀ i, i = 164 ∨ i = 167 ∨ i = 168 ∨ 170 ≤ i ∧ i ≤ 179 → entry.mem i = dirty i) ∧
      WordsAt entry.mem 257 [3,0,-21,103079215104,-6,-6] := by
  intro x P
  have lay : SpineRAM.Layout 263 274 2 := ⟨by decide, by decide, .inl (by decide)⟩
  have den : 0 < testC.denominator := test_rep.pos
  obtain ⟨u,inputs,ptr,keep⟩ := SpineRAM.dirty_input (initial dirty) lay.high den 274 p
  let s : State := {LinftySVP.Algorithm.init u with pc := 7}
  have here : At P 7 (joinedProgram body 7) := (At.self P).right.left
  unfold joinedProgram at here
  obtain ⟨entry,_,go⟩ := SpineRAM.placed (entry:=s) test_rep test_full lay pos val inputs ptr rfl
  have d := go P here.left 237 le_rfl
  have metaEq (i : ℕ) (small : i ≤ 179 ∨ 257 ≤ i ∧ i < 263 ∨ 274 ≤ i) :
      s.mem i = initial dirty i := by
    apply keep
    simp only [SpineRAM.ports, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_rg, show CacheRAM.cells 2 = 11 from rfl]
    omega
  have m : Metadata x s.mem := by
    constructor <;> rw [metaEq _ (by decide)] <;> rfl
  have tail : Guest.Clean x.firstFree s.mem := by
    intro i hi
    have big : 274 ≤ i := le_trans (Nat.le_add_right 274 _) hi
    rw [metaEq i (.inr (.inr big))]
    simp only [initial,Finsupp.onFinset_apply,ite_eq_right (Nat.not_lt.mpr big)]
  have start := start_of_descent (x:=x) d (by decide) m tail
  have read (i : ℕ) (r : 160 ≤ i ∧ i ≤ 179 ∨ 257 ≤ i ∧ i < 263) :
      entry.mem i = initial dirty i := by
    refine (d.proof.path.frame i ?_).trans (metaEq i (by omega))
    rw [SpineRAM.mem_writes,SpineRAM.mem_bank,NextNorm.mem_writes]
    omega
  refine ⟨s,entry,rfl,d.pc,d,start,?_,?_,?_⟩
  · have rest := here.right
    rw [SpineRAM.program_length] at rest
    rw [d.pc]; exact rest
  · intro i register
    rw [read i (by omega)]
    exact initial_old dirty i register
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [read _ (by decide)] <;>
      rfl

#print axioms host
#print axioms linked
#print axioms fixture
end CVPRelease.RiseLoop
