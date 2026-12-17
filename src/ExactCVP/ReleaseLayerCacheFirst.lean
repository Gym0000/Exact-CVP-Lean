import ExactCVP.ReleaseLayerCacheBoundary

/-! # Repeated zero offset at the first two spine records -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}

namespace Boundary

open WindowStep (testX testY testA testC test_full test_rep)
open SpineRAM (front pivot seed)
open LinftySVP.Algorithm (init)

def repeatedText : Text := .seq text (transferText windowLinks)
def repeatedProgram := GramRAM.code repeatedText

/-- Use a real signed seed and a singleton row with both signs. The next
record at 286 has the same offset and a different cut and variance. -/
noncomputable def repeated (v : Memory) : Memory :=
  let a := ((v.update 265 3).update 266 0).update 267 (-21)
  let b := ((a.update 268 103079215104).update 269 (-6)).update 270 (-6)
  let c := ((b.update 160 2).update 161 2).update 162 265
  let d := ((c.update 163 3).update 164 300).update 170 0
  let e := ((d.update 171 0).update 172 275).update 173 1
  let f := (((e.update 174 seed.num).update 175 seed.den).update 275 (-2)).update 276 1
  let g := ((f.update 280 0).update 281 seed.num).update 282 seed.den
  let h := ((g.update 283 1).update 284 0).update 285 0
  let i := ((h.update 286 0).update 287 1).update 288 64
  ((i.update 289 1).update 290 1).update 291 0

def children : List (Coeff 2) := [![-2,1]]

theorem repeat_input (v : Memory) : Input 265 300 testX testY 3 0 (repeated v) := by
  refine ⟨?_,?_,?_,?_,?_,?_,GramRAM.packed_iff.mpr ⟨?_,?_⟩⟩
  all_goals try solve | simp [repeated,Finsupp.update_apply]
  · intro j i
    fin_cases j <;> fin_cases i <;> norm_num [repeated,Finsupp.update_apply,testX]
  · intro i
    fin_cases i <;> norm_num [repeated,Finsupp.update_apply,testY]

theorem repeat_frame (v : Memory) :
    WeightFrame 275 300 2 front.start front.cut children front.variance (repeated v) := by
  refine ⟨front.cut_le,by decide,by decide,?_,?_,?_,?_,?_⟩
  · rw [show front.cut = 0 by decide]
    simp [repeated,Finsupp.update_apply]
  · simp [repeated,Finsupp.update_apply]
  · simp [repeated,Finsupp.update_apply,children]; rfl
  · simp only [repeated,Finsupp.update_apply]
    exact SpineRAM.seed_value
  · intro i j
    change Fin 1 at i
    change Fin 2 at j
    fin_cases i; fin_cases j <;> norm_num [repeated,Finsupp.update_apply,children] <;> rfl

theorem repeat_records (v : Memory) :
    WordsAt (repeated v) 280 (SpineRAM.record front seed) ∧
    WordsAt (repeated v) 286 (SpineRAM.record pivot (NextNorm.pack pivot.variance)) := by
  rw [SpineRAM.front_values.2.2,SpineRAM.pivot_values.2.2]
  simp [wordsAt_cons,wordsAt_nil,repeated,Finsupp.update_apply,SpineRAM.seed]

theorem previous_record {a : ℕ} {words : List ℤ} (h : WordsAt v a words)
    (lo : 257 ≤ a) (stop : a+words.length ≤ 300)
    (fr : ∀ i, 257 ≤ i → i < 300 → u i = v i) : WordsAt u a words := by
  induction words generalizing a with
  | nil => exact wordsAt_nil _ _
  | cons w ws ih =>
    rw [wordsAt_cons] at h ⊢
    rw [List.length_cons] at stop
    exact ⟨(fr a lo (by omega)).trans h.1, ih h.2 (by omega) (by omega)⟩

/-- Reconstruction at the first record followed by setup alone. Both
original spine records are still available at the return PC. -/
theorem first_zero_cut (v : Memory) :
    let s := init (repeated v)
    let P := repeatedProgram s.pc
    ∃ b z, Execution P s b 300 testX testY 3 0 ∧ Transfer P b z windowLinks ∧
      run P (ticks 2 2 0 + 12) s = PMF.pure z ∧ z.pc = s.pc+328 ∧
      WindowReady 275 300 testX testY 3 0 0 children front.variance z.mem ∧
      z.mem 217 = 0 ∧ z.mem 216 = 2 ∧ z.mem 243 = 3 ∧ z.mem 212 = 300 ∧
      CacheRAM.Materialized (cacheBase 300 2 2 0) testC z.mem ∧
      WordsAt z.mem 280 (SpineRAM.record front seed) ∧
      WordsAt z.mem 286 (SpineRAM.record pivot (NextNorm.pack pivot.variance)) := by
  intro s P
  have l : Layout 265 300 2 2 := ⟨by decide,by decide⟩
  have h : Input 265 300 testX testY 3 0 s.mem := repeat_input v
  have site : At P s.pc (repeatedProgram s.pc) := by
    change At (repeatedProgram 0) 0 (repeatedProgram 0)
    exact At.self _
  obtain ⟨b,_,placedAt⟩ := placed l h test_rep test_full (by decide) (by rfl)
  have x := placedAt P site.first
  have here : At P b.pc (windowProgram b.pc) := by rw [x.paid.pc]; exact site.second
  obtain ⟨z,mv,out,law⟩ := x.weight (f := front) l h (by decide) (repeat_frame v) here
  have p := preserved l h (stop := next 300 2 2 0) (by decide) x.paid.frame
  have keep (i : ℕ) (lo : 257 ≤ i) (hi : i < 300) : z.mem i = repeated v i :=
    (transfer_keep mv.paid.frame i (by omega)).trans (p.prior i lo hi)
  have r := repeat_records v
  refine ⟨b,z,x,mv,law,?_,out,out.input.cut.visits,out.input.cut.count,out.input.den,
    out.input.cut.original,?_,previous_record r.1 (by decide) ?_ keep,
    previous_record r.2 (by decide) ?_ keep⟩
  · rw [mv.paid.pc,x.paid.pc,Nat.add_assoc]; rfl
  · rw [show testC = current testX testY 3 0 from (current_zero ..).symm]
    exact out.cache
  · rw [SpineRAM.record_length]; decide
  · rw [SpineRAM.record_length]; decide

#print axioms repeatedProgram
#print axioms repeat_frame
#print axioms repeat_input
#print axioms first_zero_cut

end Boundary

end CVPRelease.LayerCache
