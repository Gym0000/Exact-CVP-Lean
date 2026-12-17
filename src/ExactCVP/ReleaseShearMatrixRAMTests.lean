import ExactCVP.ReleaseShearMatrixRAMThree

/-! # Closed boundary cases with dirty work and output arrays -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

namespace Tests

private def cell (a : Request) (p : ℕ) : ℤ :=
  if p = 210 then a.d
  else if p = 211 then a.m
  else if p = 212 then a.J
  else if p = 213 then a.src
  else if p = 214 then a.mat
  else if p = 215 then a.diag
  else if p = 216 then a.lift
  else if p = 217 then 900
  else if p = 218 then 950
  else if h : a.src ≤ p ∧ p-a.src < a.area then Pilot.B.tag (a.tape ⟨_,h.2⟩)
  else -77

noncomputable def dirty (a : Request) : Memory :=
  Finsupp.onFinset (Finset.range (limit a+1024))
    (fun p => if p < limit a+1024 then cell a p else 0)
    (by intro p hp; simp only [Finset.mem_range]; by_contra hn; simp [hn] at hp)

theorem fixture {a : Request} (l : Layout a (window a)) : Input a (dirty a) := by
  constructor
  · simp [dirty,cell]
  · simp [dirty,cell]
  · simp [dirty,cell]
  · simp [dirty,cell]
  · simp [dirty,cell]
  · simp [dirty,cell]
  · simp [dirty,cell]
  · intro i
    have hi : i.val < a.area := by simpa using i.isLt
    have lo := l.src
    have top : a.src + a.area ≤ limit a := l.srcEnd
    rw [dirty,Finsupp.onFinset_apply,ite_eq_left (by omega)]
    unfold cell
    split_ifs <;> try omega
    rw [List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg (fun j => Pilot.B.tag (a.tape j)) (Fin.ext (by simp))

def Check (a : Request) (ds : List ℤ) : Prop :=
  Runs (window a) text (dirty a) (ticks a) (writes a) (fun u =>
    Output a u ∧ WordsAt u a.diag ds ∧ u 255 = -77)

theorem check {d m J : ℕ} {b : Front.Bits (15*d*m)} {ds : List ℤ}
    (eq : List.ofFn (packed d m J 258 b).D = ds) :
    Check (packed d m J 258 b) ds := by
  have l := packed_layout d m J 258 b (by decide)
  apply (runs l (fixture l)).result
  intro u fr out
  refine ⟨out.output,eq ▸ Edge.rowAt_iff_words.mp out.output.diagonal,
    (fr _ (l.reg 255 (by decide) (by decide))).trans ?_⟩
  simp [dirty,cell,packed]

def exampleTape : Front.Bits (15*1*2) :=
  fun k => decide (k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 28)

def exampleAt (j : ℕ) := packed 1 2 j 258 exampleTape

theorem empty (j : ℕ) : Check (packed 0 0 j 258 (fun _ => false)) [] :=
  check rfl

theorem noRows (j : ℕ) : Check (packed 0 3 j 258 (fun _ => false)) [1,1,1] :=
  check rfl

theorem noCols : Check (packed 1 0 1 258 (fun _ => false))
    (List.replicate 13 2 ++ [1,1]) := check (by decide)

theorem root : Check (exampleAt 0) (List.replicate 17 1) := check (by decide)
theorem beforeTurn : Check (exampleAt 2) (List.replicate 14 2 ++ [1,1,1]) := check (by decide)
theorem fullTurn : Check (exampleAt 3) (List.replicate 15 2 ++ [1,1]) := check (by decide)
theorem afterTurn : Check (exampleAt 4) ([4] ++ List.replicate 14 2 ++ [1,1]) :=
  check (by decide)
theorem secondTurn : Check (exampleAt 18) (List.replicate 15 4 ++ [1,1]) := check (by decide)
theorem scaledCut : Check (packed 2 1 19 258 (fun _ => true))
    ([8,8] ++ List.replicate 28 4 ++ [1]) := check (by decide)

/-- Even with an empty square the program performs the full doubling loop,
whose count can exceed the address ceiling. -/
theorem largeLevel :
    let a := packed 0 0 9000 258 (fun _ => false)
    (window a).hi < a.exponent ∧ ticks a = 3031 ∧ stores a = 0 ∧ Check a [] :=
  ⟨by decide,by decide,by decide,empty _⟩

/-- Non-symmetric bit pattern. At level zero the diagonal is one but
the upper-right block still has to be present. -/
theorem rootShear :
    let a := exampleAt 0
    Runs (window a) text (dirty a) (ticks a) (writes a) (fun u =>
      WordsAt u a.lift ([0,1,1,1] ++ List.replicate 24 0 ++ [1,0]) ∧
      u (a.mat+15) = 0 ∧ u (a.mat+16) = 1 ∧
      u (a.mat+17+15) = 1 ∧ u (a.mat+17+16) = 1 ∧
      u (a.mat+14*17+15) = 1 ∧ u (a.mat+14*17+16) = 0 ∧
      u (a.mat+15*17) = 0 ∧ u (a.mat+16*17+16) = 1) := by
  intro a
  apply root.result
  intro u _ out
  have e : zm a.B = [0,1,1,1] ++ List.replicate 24 0 ++ [1,0] := by decide
  have mat := out.1.matrix
  exact ⟨e ▸ out.1.words.binary,
    mat (0 : Fin 17) (15 : Fin 17), mat (0 : Fin 17) (16 : Fin 17),
    mat (1 : Fin 17) (15 : Fin 17), mat (1 : Fin 17) (16 : Fin 17),
    mat (14 : Fin 17) (15 : Fin 17), mat (14 : Fin 17) (16 : Fin 17),
    mat (15 : Fin 17) (0 : Fin 17), mat (16 : Fin 17) (16 : Fin 17)⟩

theorem stale : let m := dirty (exampleAt 4)
    m 20 = -77 ∧ m 256 = -77 ∧ m 288 = -77 ∧ m 577 = -77 ∧ m 594 = -77 := by
  simp only [dirty,Finsupp.onFinset_apply]
  decide

def caller : Program := (List.replicate 7 .halt ++ code 7) ++ [.halt]
noncomputable def entry : State where
  mem := dirty (exampleAt 4)
  pc := 7
  time := 19
  peak := 0
  halted := false

theorem embedded : ∃ z, Execution (exampleAt 4) caller entry z ∧
    z.pc = 80 ∧ z.mem 288 = 4 ∧ z.mem 306 = 2 ∧ z.mem 304 = 1 ∧ z.mem 255 = -77 := by
  have l := packed_layout 1 2 4 258 exampleTape (by decide)
  have codeAt : At caller 7 (code 7) := (At.self caller).left.right
  obtain ⟨z,e⟩ := placed (s := entry) l (fixture l) rfl codeAt
  have mat := e.result.output.matrix
  refine ⟨z,e,e.pc,mat (0 : Fin 17) (0 : Fin 17),mat (1 : Fin 17) (1 : Fin 17),mat (0 : Fin 17) (16 : Fin 17),
    (e.result.frame _ (l.reg 255 (by decide) (by decide))).trans ?_⟩
  change dirty (exampleAt 4) 255 = -77
  simp only [dirty,Finsupp.onFinset_apply]
  decide

def imageWindow : Window := ⟨258,1024,64,by decide⟩

theorem sample_layout : Layout (exampleAt 4) imageWindow := by
  have l := packed_layout 1 2 4 258 exampleTape (by decide)
  exact ⟨l.src,l.mat,l.diag,l.lift,by decide,by decide,by decide,by decide,
    l.source,l.md,l.mb,l.db,by decide⟩

theorem saved : Saved (exampleAt 4) 900 950 (fun _ => -77) (dirty (exampleAt 4)) := by
  refine ⟨⟨?_,?_,?_⟩,by decide,?_⟩
  · simp [dirty,cell]
  · simp [dirty,cell]
  · intro i
    have hi : i.val < 17 := i.isLt
    rw [dirty,Finsupp.onFinset_apply]
    have eq : limit (exampleAt 4) = 624 := rfl
    rw [eq,ite_eq_left (by omega)]
    unfold cell
    have src : (exampleAt 4).src = 258 := rfl
    have area : (exampleAt 4).area = 30 := rfl
    split_ifs <;> try omega
    rfl
  · apply Finset.disjoint_left.mpr
    intro i hi mem
    have endi := sample_layout.tight.inside i (Finset.mem_union_right _ mem)
    change i < 624 at endi
    rw [mem_rg] at hi
    omega

/-- A signed product with two nonzero entries in row 1 and a scaled
first diagonal entry. The returned array contains all seventeen entries. -/
theorem signed :
    let a := exampleAt 4
    Runs imageWindow imageText (dirty a) (imageTicks a) (imageWrites a 950)
      (fun u => WordsAt u 950 ([-385,-308] ++ List.replicate 12 (-154) ++ [-231,-77,-77])) := by
  intro a
  have lay : MatVec.Layout imageWindow a.mat 900 950 a.n a.n :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,
     apart_disjoint (.inl (by decide)),apart_disjoint (.inl (by decide))⟩
  have fit : Edge.Fits 7 (fun _ : Fin a.n => -77) := fun _ => (by decide : bits (-77) ≤ 7)
  apply (image_runs sample_layout (fixture sample_layout.tight) lay saved fit (by decide)).result
  intro u _ ans
  have e : vw (Shear.applyT a.M a.J (fun _ => -77)) =
      [-385,-308] ++ List.replicate 12 (-154) ++ [-231,-77,-77] := by decide
  rw [← e]
  exact ans.1

theorem threeDirty :
    let a := exampleAt 4
    let s := (dirty a).update 216 (-9999)
    Runs (window a) threeText s (threeTicks a) (threeWrites a)
      (fun u => Words a u ∧ u 216 = 594) := by
  intro a s
  have l : Layout a (window a) := sample_layout.tight
  have h := fixture l
  have pre : ThreeInput a (dirty a) :=
    ⟨h.dim,h.cols,h.level,h.src,h.mat,h.diag,h.tags,rfl⟩
  have fr : SameOutside (threeWrites a) (dirty a) s :=
    (SameOutside.refl _ _).update (by simp [threeWrites]) _
  exact (three_runs l (pre.frame l fr)).result fun _ _ o => ⟨o.1,o.2.1⟩

end Tests
end CVPRelease.ShearMatrixRAM
