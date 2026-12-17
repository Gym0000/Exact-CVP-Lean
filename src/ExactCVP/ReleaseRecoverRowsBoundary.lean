import ExactCVP.ReleaseRecoverRowsHalt

/-! # Boundary runs in a larger host

The instruction after the decoder would destroy the frontier. The test
stops on that instruction. Every unspecified word below the pad, even
the output space, can contain arbitrary old data.
-/
namespace CVPRelease.RecoverRows.Boundary

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm (Program State Memory init run)
open RSA.RAM.Lib.Compose (apart_disjoint)

def host : Program := [.halt,.halt] ++ code 2 ++ [.const 111 (-1),.halt]

theorem here : Guest.Placed host 2 (code 2) := by
  intro i hi
  have le : 2+i < (([.halt,.halt] : Program) ++ code 2).length := by
    rw [List.length_append]
    exact Nat.add_lt_add_left hi 2
  rw [host,List.getElem?_append_left le,List.getElem?_append_right (Nat.le_add_right 2 i)]
  rw [show ([.halt,.halt] : Program).length = 2 from rfl, Nat.add_sub_cancel_left]

theorem after : host[64]? = some (.const 111 (-1)) := by
  have len : (([.halt,.halt] : Program) ++ code 2).length = 64 := by
    rw [List.length_append,length]
    rfl
  rw [host,List.getElem?_append_right len.le,len]
  rfl

noncomputable def caller (pad : ℕ) (f : ℕ → ℤ) : State :=
  let m : Memory := Finsupp.onFinset (Finset.range pad)
    (fun i => if i < pad then f i else 0) (by
      intro i nz
      by_contra h
      exact nz (ite_eq_right (mt Finset.mem_range.mpr h)))
  {init m with pc := 2}

theorem clean (pad : ℕ) (f : ℕ → ℤ) : Guest.Clean pad (caller pad f).mem := by
  intro i hi
  change (if i < pad then f i else 0) = 0
  exact ite_eq_right (not_lt_of_ge hi)

def bases : Bases := ⟨265,273,277,281,285,287⟩

def source : Arrays 2 2 2 4 where
  X := ![![-7,2],![1,4],![-3,-6],![2,-5]]
  mid := ![(0,1),(3,2)]
  diff := ![(2,3),(1,0)]

def tables : Twice.Tables 2 2 2 2 where
  midPair := ![(![-7,2],![1,4]),(![2,-5],![-3,-6])]
  diffPair := ![(![-3,-6],![2,-5]),(![1,4],![-7,2])]
  other := ![![3,-10],![-2,1]]
  hu := by decide
  hv := by decide
  hw := by decide

def shift : Coeff 2 := ![-1,3]

def words (p : TripleIndex 2 2 2) (tag : ℤ) (old : ℕ → ℤ) : ℕ → ℤ
  | 111 => 289
  | 141 => tag
  | 142 => p.1.val
  | 143 => p.2.1.val
  | 144 => p.2.2.val
  | 258 => 2
  | 259 => 265
  | 260 => 273
  | 261 => 277
  | 262 => 281
  | 263 => 285
  | 264 => 287
  | 265 => -7
  | 266 => 2
  | 267 => 1
  | 268 => 4
  | 269 => -3
  | 270 => -6
  | 271 => 2
  | 272 => -5
  | 273 => 0
  | 274 => 1
  | 275 => 3
  | 276 => 2
  | 277 => 2
  | 278 => 3
  | 279 => 1
  | 280 => 0
  | 281 => 3
  | 282 => -10
  | 283 => -2
  | 284 => 1
  | 285 => -1
  | 286 => 3
  | i => old i

theorem layout : Layout bases 289 2 2 2 2 4 := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,?_,⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,⟨?_,?_⟩⟩
  all_goals first | exact apart_disjoint (.inl (by decide)) | decide

theorem ready (p : TripleIndex 2 2 2) (tag : ℤ) (old : ℕ → ℤ) :
    Ready bases 289 4 source tables shift (caller 289 (words p tag old)).mem := by
  refine ⟨layout,⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> exact ⟨rfl,rfl⟩
  · intro i; fin_cases i <;> exact ⟨rfl,rfl⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> rfl

theorem paid (p : TripleIndex 2 2 2) (tag : ℤ) (old : ℕ → ℤ) :
    let s := caller 289 (words p tag old)
    ∃ z, run host 87 s = PMF.pure z ∧ z.pc = 64 ∧
      z.time ≤ s.time + (budget 2 289 4 2 4 2).time ∧
      z.mem 111 = 289 ∧ z.mem 141 = tag ∧ Guest.Clean 289 z.mem ∧
      z.mem 287 = tables.decode shift p 0 ∧ z.mem 288 = tables.decode shift p 1 := by
  intro s
  obtain ⟨z,r⟩ := placed (s := s) (p := p) (ready p tag old) ⟨rfl,rfl,rfl⟩ rfl here
  exact ⟨z,r.run_eq,r.physical.pc,r.time,r.result.frontier,r.result.frame 141
    (by rw [mem_writes]; decide),r.result.clean 289 le_rfl (clean _ _),
    r.result.stored 0,r.result.stored 1⟩

/-- The fallback has distinct ordered pairs. Its first numerator is -11,
so Euclidean division gives -6 before adding 3 and -1. -/
theorem fallback (old : ℕ → ℤ) :
    let s := caller 289 (words (0,0,0) 0 old)
    ∃ z, run host 87 s = PMF.pure z ∧ z.mem 141 = 0 ∧ z.mem 287 = -4 ∧ z.mem 288 = -5 := by
  intro s
  obtain ⟨z,path,_,_,_,tag,_,x,y⟩ := paid (0,0,0) 0 old
  exact ⟨z,path,tag,x.trans (by decide),y.trans (by decide)⟩

theorem last (old : ℕ → ℤ) :
    let s := caller 289 (words (1,1,1) 1 old)
    ∃ z, run host 87 s = PMF.pure z ∧ z.mem 287 = 0 ∧ z.mem 288 = -1 ∧ z.mem 111 = 289 := by
  intro s
  obtain ⟨z,path,_,_,ptr,_,_,x,y⟩ := paid (1,1,1) 1 old
  exact ⟨z,path,x.trans (by decide),y.trans (by decide),ptr⟩

#print axioms host
#print axioms paid
#print axioms fallback
#print axioms last

end CVPRelease.RecoverRows.Boundary

namespace CVPRelease.RecoverRows.Boundary
open Spec (Coeff)
open LinftySVP.Algorithm (run)
open RSA.RAM.Lib.Compose (apart_disjoint)

/-- Unequal returned indices, keeping the first midpoint and the last
difference. Reusing the midpoint IDs would give an incorrect result. -/
theorem mixed (old : ℕ → ℤ) :
    let s := caller 289 (words (0,1,1) 1 old)
    ∃ z, run host 87 s = PMF.pure z ∧ z.mem 287 = -2 ∧ z.mem 288 = 8 := by
  intro s
  obtain ⟨z,path,_,_,_,_,_,x,y⟩ := paid (0,1,1) 1 old
  exact ⟨z,path,x.trans (by decide),y.trans (by decide)⟩

def bigID : ℕ := Nat.pow 2 80
def emptyBases : Bases := ⟨269,265,267,269,269,269⟩
def emptyRow : Coeff 0 := Fin.elim0
def emptyTables : Twice.Tables 0 1 1 1 :=
  ⟨fun _ => (emptyRow,emptyRow),fun _ => (emptyRow,emptyRow),fun _ => emptyRow,
    by decide,by decide,by decide⟩
def emptySource : Arrays 0 1 1 (bigID+1) :=
  ⟨fun _ => emptyRow,fun _ => (⟨bigID,by omega⟩,⟨0,by omega⟩),
    fun _ => (⟨0,by omega⟩,⟨bigID,by omega⟩)⟩

def emptyWords (old : ℕ → ℤ) : ℕ → ℤ
  | 142 | 143 | 144 | 258 | 266 | 267 => 0
  | 259 | 262 | 263 | 264 => 269
  | 260 => 265
  | 261 => 267
  | 265 | 268 => bigID
  | i => old i

theorem empty_ready (old : ℕ → ℤ) :
    Ready emptyBases 269 0 emptySource emptyTables emptyRow (caller 269 (emptyWords old)).mem := by
  have l : Layout emptyBases 269 0 1 1 1 (bigID+1) := by
    refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,?_,⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,⟨?_,?_⟩⟩
    all_goals first | exact apart_disjoint (.inl (by decide)) | decide
  refine ⟨l,⟨fun _ j => Fin.elim0 j,fun _ j => Fin.elim0 j,fun j => Fin.elim0 j⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      fun _ j => Fin.elim0 j,?_,?_,fun _ j => Fin.elim0 j,fun j => Fin.elim0 j⟩⟩
  all_goals intro i; fin_cases i; exact ⟨rfl,rfl⟩

/-- The output interval has length zero at the pad. Huge IDs are still
loaded. No high cell can be changed even temporarily. -/
theorem zero (old : ℕ → ℤ) :
    let s := caller 269 (emptyWords old)
    ∃ z, run host 39 s = PMF.pure z ∧ z.pc = 64 ∧ z.mem 111 = old 111 ∧
      ∀ j ≤ 39, ∀ u ∈ (run host j s).support, ∀ i ≥ 257, u.mem i = s.mem i := by
  intro s
  obtain ⟨z,r⟩ := placed (s := s) (p := (0,0,0)) (empty_ready old) ⟨rfl,rfl,rfl⟩ rfl here
  refine ⟨z,r.run_eq,r.physical.pc,r.result.frontier,?_⟩
  intro j hj u hu i hi
  exact r.physical.frame j hj u hu i (by rw [mem_writes]; omega)

#print axioms mixed
#print axioms zero
end CVPRelease.RecoverRows.Boundary
