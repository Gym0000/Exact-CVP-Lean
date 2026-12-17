import ExactCVP.ReleaseDownStartTests

/-! # A full cut, zero-width child rows and a live canonical cache -/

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

open SpineRise (Exec Path fetch fetchWrites)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

variable {i k f ch b c w : ℕ} {xs : List (Coeff (n-k))}

namespace Tests
open WindowStep (testA testData test_lengths)
open ForestArgs (listArgs)

/-- The empty suffix has no coefficient words, for any number of child rows.
The saved descriptor is adjacent to the original spine record. -/
theorem full_cut (t : Fin 2 → ℚ) (c : ℕ) (dirty : Memory) (children : List (Coeff (2-2))) :
    let x := listArgs 2 0 c 1 302
    let D := Twice.inputDen testA t
    let P := exitProgram 0
    (Projector.step testA (SpineRise.ratio largePair) 2).cut.val = 2 ∧
    (Projector.step testA (SpineRise.ratio largePair) 2).index = 1 ∧
    ∃ entry z : State, entry.pc = 0 ∧ entry.mem 148 = dirty 148 ∧ entry.mem 188 = dirty 188 ∧
      entry.mem 205 = dirty 205 ∧ entry.mem 218 = dirty 218 ∧
      run P 22 entry = PMF.pure z ∧ z.pc = 22 ∧ z.mem 148 = 282 ∧
      z.mem 184 = 271 ∧ z.mem 142 = 0 ∧ z.mem 143 = (c : ℤ) ∧ z.mem 146 = 302 ∧
      LayerTables.Context x largePair 271 children.length 2 2 ∧
      LayerScale.Feed x (GramScale.columns testA t) (GramScale.rhs testA t)
        D 265 302 2 children largePair z ∧
      CacheRAM.Materialized 271 (LevelReuse.prepare testA t) z.mem := by
  intro x D P
  have choice : (Projector.step testA (SpineRise.ratio largePair) 2).cut.val = 2 ∧
      (Projector.step testA (SpineRise.ratio largePair) 2).index = 1 := by
    rw [Projector.step,large_value,
      show Projector.squares testA = testData from
        (funext (Projector.squares_eq testA)).trans test_lengths]
    decide
  let ds : List ℤ := [-7,3,4,-11,6,7,8,0,c,10,11,12,13,14]
  let X := GramScale.columns testA t
  let y := GramScale.rhs testA t
  obtain ⟨u,h,saved,_⟩ := fixture X y (GramRebase.original testA t).pos (by decide)
    (by decide : minimum 2 2 ≤ 296) largePair dirty ds rfl
  have srcFields : Fields 296 0 c u := Fields.of_words rfl saved rfl rfl
  let raw (r : ℕ) : ℤ :=
    if 257 ≤ r then
      if r < 296 then u r else [0,largePair.num,largePair.den,1,2,1][r-296]?.getD 0
    else if r = 160 then 2 else if r = 161 then 2 else if r = 162 then 265
    else if r = 163 then D else if r = 164 then 302 else if r = 165 then 296
    else if r = 166 then 271 else if r = 167 then 302 else if r = 168 then children.length
    else if r = 170 then 0 else if r = 171 then largePair.num else if r = 172 then largePair.den
    else if r = 173 then 1 else if r = 174 then 2 else if r = 175 then 1
    else if r = 176 then 2 else if 177 ≤ r ∧ r ≤ 179 then 0
    else if r = 217 then 296 else dirty r
  let e := LinftySVP.Algorithm.init (clip 302 raw)
  have low (r : ℕ) (hr : r < 257) : e.mem r = raw r :=
    clip_read (by omega : r < 302) raw
  have old : Earlier 296 u e.mem := by
    intro r lo hi
    change clip 302 raw r = _
    rw [clip_read (by omega)]
    simp [raw,lo,hi]
  have md : Restored 2 2 265 D 296 271 302 302 children.length 1 2 largePair e.mem := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [low _ (by decide)];rfl
  have mat : CacheRAM.Materialized 271 (cache D X y) e.mem := by
    refine SpineRAM.cache_keep h.resident (fun r l r' => old r ?_ ?_)
    all_goals simp only [CacheRAM.cells] at l r';omega
  have src : Sources X y D 265 271 296 0 c 302 302 2 children e.mem := by
    refine ⟨h.layout,by decide,by decide,by decide,le_rfl,by decide,by simp,
      srcFields.keep (by decide) old,old.packed (by decide) h.layout.packedEnd h.packed,
      mat,?_,clip_clean 302 raw⟩
    intro i j
    exact Fin.elim0 j
  have site : At P e.pc (exitProgram e.pc) := At.self _
  obtain ⟨_,_,ctx,z,_,go,pc,_,_,_,_,desc,addr,cacheAt,args,feed⟩ :=
    exit_original (A:=testA) (t:=t) md src rfl site
  refine ⟨choice.1,choice.2,e,z,rfl,?_,?_,?_,?_,go,pc,desc,addr,args.depth,args.exponent,
    args.pointer,ctx,feed,cacheAt⟩
  all_goals rw [low _ (by decide)];rfl

#print axioms full_cut
end Tests
end CVPRelease.DownStart
