import ExactCVP.ReleaseIncumbentLast

/-! # Concrete placed boundary runs in a larger caller -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

namespace Boundary

/-- There are instructions on both sides. The continuation destroys
the tag if executed one tick past the requested extraction. -/
def program : Program := [.halt,.halt] ++ lastCode 2 ++ [.const 141 (-1),.halt]

theorem here : At program 2 (lastCode 2) :=
  last_placement [.halt,.halt] [.const 141 (-1),.halt]

theorem updateHere : At program 2 (code 2) :=
  At.first (a := lowered text) (b := lowered extractText) here

theorem after : program[83]? = some (.const 141 (-1)) := by
  have len : ([.halt,.halt] ++ lastCode 2 : Program).length = 83 := by
    rw [List.length_append, lastCode, fragment_length, last_size]
    rfl
  rw [program, List.getElem?_append_right len.le, len]
  rfl

def giant : ℤ := Int.ofNat (Nat.shiftLeft 1 8192)

theorem shift_width (n : ℕ) : bits (Int.ofNat ((1 : ℕ) <<< n)) = n+1 := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.size_pow

theorem giant_width : bits giant = 8193 := shift_width 8192

/-- Arbitrary contents are allowed even in the high part of the test memory. -/
noncomputable def caller (words : ℕ → ℤ) : State :=
  let m : Memory := Finsupp.onFinset (Finset.range 400)
    (fun i => if i < 400 then words i else 0) (by
      intro i nz
      by_contra h
      exact nz (ite_eq_right (mt Finset.mem_range.mpr h)))
  { init m with pc := 2 }

def garbage (i : ℕ) : ℤ :=
  if i = 141 ∨ i = 250 then 0 else if i = 145 then -giant else giant

/-- Both flags are clear. Even the descriptors, all scratch, the
compiler control cell and every stale coordinate have giant contents. -/
theorem giant_abort :
    let s := caller garbage
    s.mem 251 = giant ∧ s.mem 252 = giant ∧ s.mem 253 = giant ∧ s.mem 145 = -giant ∧
    ∃ z, run program 3 s = PMF.pure z ∧ z.pc = 77 ∧ z.time = s.time + abortTime 2 ∧
      z.mem 141 = 0 ∧ z.mem 142 = giant ∧ z.mem 145 = -giant ∧
      ∀ j < 3, ∀ v ∈ (run program j s).support,
        program[v.pc]?.map (memoryAddresses v.mem) = some [if j = 0 then 250 else 256] := by
  intro s
  obtain ⟨z,ret,_,mem,clock,read⟩ := abort_placed (W := finishWindow) (s := s) (L := 77)
    (by decide) rfl rfl updateHere (by change 2+75 ≤ 77; decide)
  refine ⟨rfl,rfl,rfl,rfl,z,ret.span.run,ret.pc,clock,?_,?_,?_,fun j hj v hv => (read j hj v hv).2.2⟩
  all_goals simp [mem,Finsupp.update_apply]; rfl

def mixed : Split.IntInput 4 1 2 2 :=
  ⟨fun i r => if i.val = 3 then (if r.val = 0 then -7 else 2)
      else if r.val = 0 then 5 else 4,
    fun _ r => if r.val = 0 then 3 else -6,
    fun i r => if i.val = 0 then 10 else if r.val = 0 then 2 else 1,
    by decide,by decide,by decide⟩

theorem giant_fallback :
    let s := caller garbage
    ∃ z, run program 9 s = PMF.pure z ∧ z.pc = 83 ∧ z.mem 141 = 0 ∧
      z.mem 142 = 0 ∧ z.mem 143 = 0 ∧ z.mem 144 = 0 ∧ z.mem 145 = -giant := by
  intro s
  obtain ⟨z,ret,out,_,key⟩ := empty_last (W := finishWindow) (s := s) (L := 83)
    mixed (by decide) rfl rfl rfl here (by change 2+81 ≤ 83; decide)
  exact ⟨z,ret.span.run,ret.pc,out.cache,out.triple.x,out.triple.y,out.triple.z,key⟩

def tailBlock : Split.BlockId 4 1 2 3 :=
  (⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)
def firstPoint : TripleIndex 4 1 2 := (0,0,0)
def lastPoint : TripleIndex 4 1 2 := (3,0,1)
def pad₁ : Coord 3 := (1,1,2)
def pad₂ : Coord 3 := (2,2,2)

theorem repeated_padding :
    pad₁ ≠ pad₂ ∧ (mixed.search (T := 3) (by decide)).lift tailBlock pad₁ = lastPoint ∧
      (mixed.search (T := 3) (by decide)).lift tailBlock pad₂ = lastPoint ∧
      mixed.cost firstPoint = 388 ∧ mixed.cost lastPoint = 13 := by decide

def signedWords (p : Coord 3) (dirty : ℕ → ℤ) : ℕ → ℤ
  | 130 => 4
  | 131 => 1
  | 132 => 2
  | 133 => 2
  | 134 => 3
  | 135 => 300
  | 136 => 310
  | 137 => 320
  | 138 => 1
  | 139 => 0
  | 140 => 0
  | 141 => 1
  | 142 => 0
  | 143 => 0
  | 144 => 0
  | 145 => 388
  | 250 => 1
  | 251 => p.1.val
  | 252 => p.2.1.val
  | 253 => p.2.2.val
  | 300 | 302 | 304 => 5
  | 301 | 303 | 305 => 4
  | 306 => -7
  | 307 => 2
  | 310 => 3
  | 311 => -6
  | 320 | 321 => 10
  | 322 => 2
  | 323 => 1
  | i => dirty i

theorem mixed_fit : Fits mixed 4 := by
  constructor <;> intro i r <;> fin_cases i <;> fin_cases r <;> decide

theorem mixed_input (p : Coord 3) (dirty : ℕ → ℤ) :
    Input mixed 300 310 320 tailBlock (some firstPoint) (some p) (caller (signedWords p dirty)).mem := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,
    ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,repeated_padding.2.2.2.1.symm⟩⟩
  constructor <;> intro i r <;> fin_cases i <;> fin_cases r <;> rfl

/-- Both padded replies give the signed sums -2 and -3. They displace
the old key 388 with 13, independently of all unspecified words. -/
theorem negative_rows (p : Coord 3) (pad : p = pad₁ ∨ p = pad₂) (dirty : ℕ → ℤ) :
    let s := caller (signedWords p dirty)
    ∃ z, run program 74 s = PMF.pure z ∧ z.pc = 83 ∧ z.mem 141 = 1 ∧ z.mem 142 = 3 ∧
      z.mem 143 = 0 ∧ z.mem 144 = 1 ∧ z.mem 145 = 13 ∧ z.mem 210 = dirty 210 ∧
      z.mem 220 = dirty 220 ∧ z.mem 251 = p.1.val := by
  intro s
  have high : High 300 310 320 := ⟨by decide,by decide,by decide⟩
  obtain ⟨z,ret,_,input,out⟩ := last_placed (s := s) (L := 83) (by decide)
    (layout _ _ _ _ _ _ high) mixed_fit (mixed_input p dirty) rfl here (by change 2+81 ≤ 83; decide)
  have lift : (mixed.search (T := 3) (by decide)).lift tailBlock p = lastPoint := by
    rcases pad with rfl | rfl
    · exact repeated_padding.2.1
    · exact repeated_padding.2.2.1
  have cheaper : ¬mixed.cost firstPoint ≤ mixed.cost lastPoint := by decide
  have choice : Split.prefer mixed.cost (some firstPoint)
      ((mixed.search (by decide)).candidate tailBlock (some p)) = some lastPoint := by
    simp [Split.Search.candidate,lift,Split.prefer,cheaper]
  rw [choice] at out ret
  have count : ticks mixed (by decide) tailBlock (some firstPoint) (some p) = 73 := by
    rw [ticks,lift,saveTicks,ite_eq_right cheaper]
    rfl
  rw [count] at ret
  obtain ⟨flag,x,y,zv,key⟩ := out.cache
  have framed := (ret.frame _ le_rfl z (by rw [ret.span.run, PMF.mem_support_pure_iff]))
  exact ⟨z,ret.span.run,ret.pc,flag,x,y,zv,key.trans repeated_padding.2.2.2.2,
    framed 210 (by decide),framed 220 (by decide),input.result.2.1⟩

def firstBlock : Split.BlockId 4 1 2 3 :=
  (⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)

def defended (i : ℕ) : ℤ :=
  if i = 138 then 0 else if i = 142 then 3 else if i = 144 then 1
  else if i = 145 then 13 else signedWords (0,0,0) garbage i

/-- Reversing the scores leaves all five cache cells unwritten at every
prefix. The caller's destructive next instruction really is executable. -/
theorem strictly_worse :
    let s := caller defended
    ∃ z y, run program 71 s = PMF.pure z ∧ z.pc = 83 ∧
      z.mem 141 = 1 ∧ z.mem 142 = 3 ∧ z.mem 143 = 0 ∧ z.mem 144 = 1 ∧ z.mem 145 = 13 ∧
      (∀ j ≤ 70, ∀ v ∈ (run program j s).support, SameOutside scratch s.mem v.mem) ∧
      run program 72 s = PMF.pure y ∧ y.mem 141 = -1 := by
  intro s
  have input : Input mixed 300 310 320 firstBlock (some lastPoint) (some (0,0,0)) s.mem := by
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,
      ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,repeated_padding.2.2.2.2.symm⟩⟩
    constructor <;> intro i r <;> fin_cases i <;> fin_cases r <;> rfl
  have high : High 300 310 320 := ⟨by decide,by decide,by decide⟩
  have lay := layout 4 1 2 2 3 4 high
  obtain ⟨v,step,_,_,out,_⟩ := update_placed (L := 83) (s := s) (by decide)
    lay mixed_fit input rfl updateHere (by change 2+75 ≤ 83; decide)
  have path : Return (window 4 1 2 2 3 300 310 320 4) 83 program s v 75 70 scratch := step
  have kept : Cached mixed (some lastPoint) v.mem := out.cache
  have pc : v.pc = 77 := path.pc
  have ext : At program v.pc (extractCode v.pc) := by
    rw [pc]
    exact At.second (a := lowered text) (b := lowered extractText) here
  obtain ⟨z,ret,_,_,done,_⟩ := extract_placed (L := 83) lay.room kept path.live ext
    (by rw [pc])
  have endPC : z.pc = 83 := by rw [ret.pc,pc]
  have full : run program (70+1) s = PMF.pure z := by
    rw [run_add,path.span.run,PMF.pure_bind]
    exact ret.span.run
  have fetch : program[z.pc]? = some (.const 141 (-1)) := endPC.symm ▸ after
  obtain ⟨flag,x,y,zv,key⟩ := done.cache
  refine ⟨z,constState z 141 (-1),full,endPC,flag,x,y,zv,key.trans repeated_padding.2.2.2.2,
    path.frame,?_,?_⟩
  · change run program (70+1+1) s = _
    rw [run_add,full,PMF.pure_bind,run_one,step_const _ _ _ _ ret.live fetch]
  · change (z.mem.update 141 (-1)) 141 = -1
    simp

#print axioms strictly_worse
#print axioms giant_abort
#print axioms giant_fallback
#print axioms repeated_padding
#print axioms negative_rows

end Boundary

end CVPRelease.Incumbent
