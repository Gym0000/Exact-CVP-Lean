import ExactCVP.ReleaseQueryRAMPrepared

/-! # Empty shapes and a signed rectangular RAM fixture -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

namespace Boundary

/-- Empty columns retain both dimensions. Every input interval can be
empty at the output base. There is no initialization of scratch or output. -/
theorem no_columns (m : ℕ) (args : Args 258 258 258 m 0 1 s) :
    Runs (window 258 258 258 m 0 1) queryText s 9 (writes 258 m 0)
      (fun u => WordsAt u 258 [(m : ℤ),0] ∧ u 260 = s 260 ∧ u 220 = s 220) := by
  have lay : Layout (window 258 258 258 m 0 1) 258 258 258 m 0 :=
    canonical (by decide) (by decide) (by decide) (by simp [rg]) (by simp [rg])
  have inp : Input 258 258 258 1 (0 : Mat m 0) 1 s :=
    ⟨args,fun _ j => j.elim0,fun i => i.elim0⟩
  have h := rational_run lay inp ⟨by decide,le_rfl,fun _ j => j.elim0,fun i => i.elim0⟩ le_rfl
  rw [ticks_eq,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at h
  apply h.result
  exact fun _ fr out => ⟨wordsAt_cons.mpr ⟨out.1.rows,wordsAt_cons.mpr
    ⟨out.1.cols,wordsAt_nil _ _⟩⟩,fr 260 (by rw [mem_writes,count,Nat.mul_zero]; omega),
    fr 220 (by rw [mem_writes]; omega)⟩

/-- A nonempty right matrix and zero rows still execute only the header and exit. -/
theorem no_rows (args : Args 258 258 262 0 2 1 s)
    (hd : TableAt s 258 (1 : Mat 2 2)) :
    Runs (window 258 258 262 0 2 1) queryText s 9 (writes 262 0 2)
      (fun u => WordsAt u 262 [0,2] ∧ TableAt u 258 (1 : Mat 2 2)) := by
  have lay : Layout (window 258 258 262 0 2 1) 258 258 262 0 2 :=
    canonical (by decide) (by decide) (by decide) (by simp [rg]) (apart_disjoint (.inl le_rfl))
  have inp : Input 258 258 262 1 (0 : Mat 0 2) 1 s := ⟨args,fun i => i.elim0,hd⟩
  have h := rational_run lay inp ⟨by decide,le_rfl,fun i => i.elim0,identity_fits 2 le_rfl⟩ le_rfl
  apply h.result
  exact fun _ _ out => ⟨wordsAt_cons.mpr ⟨out.1.rows,wordsAt_cons.mpr
    ⟨out.1.cols,wordsAt_nil _ _⟩⟩,out.2.right⟩

def left : Mat 3 2 := !![-3,6; 4,-2; 0,0]
def right : Mat 2 2 := !![2,-1; 1,-3]
def answer : Basis 3 2 := !![0,-5/2; 1,1/3; 0,0]
def expected : List ℤ := [3,2,0,1,-5,2,1,1,1,3,0,1,0,1]

theorem signed_values : Rect.computeQuery (rational left 6) right = answer := by
  rw [Rect.computeQuery_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [left,right,rational,answer,Matrix.mul_apply,Fin.sum_univ_two]

theorem signed_fields : Spec.basisFields answer = expected := by decide +kernel

theorem signed_bounds : Bounds 3 6 left right := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- Only argument registers and the two source intervals are installed.
The old contents of the adjacent destinations are arbitrary. -/
noncomputable def fixture (s : Memory) : Memory :=
  let a := (((s.update 230 3).update 231 2).update 232 258).update 233 264
  let b := ((a.update 234 268).update 235 6).update 204 282
  let c := ((b.update 258 (-3)).update 259 6).update 260 4
  let d := ((c.update 261 (-2)).update 262 0).update 263 0
  (((d.update 264 2).update 265 (-1)).update 266 1).update 267 (-3)

theorem sample (s : Memory) : Input 258 264 268 6 left right (fixture s) ∧
    fixture s 204 = 282 := by
  have l : Spec.rows left = [-3,6,4,-2,0,0] := by decide +kernel
  have d : Spec.rows right = [2,-1,1,-3] := by decide +kernel
  rw [input_iff, l, d]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · constructor <;> simp [fixture,Finsupp.update_apply]
  · simp [fixture,wordsAt_cons,Finsupp.update_apply]
  · simp [fixture,wordsAt_cons,Finsupp.update_apply]
  · simp [fixture,Finsupp.update_apply]

def testWindow := DenomRAM.window 619 11

theorem signed_layout : Layout testWindow 258 264 268 3 2 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    apart_disjoint (.inl (by decide)),apart_disjoint (.inl le_rfl)⟩

theorem signed_run (s : Memory) :
    Runs testWindow queryText (fixture s) (ticks 3 2 3) (writes 268 3 2)
      (fun u => WordsAt u 268 expected ∧ u 282 = s 282 ∧ u 229 = s 229) := by
  have h := rational_run signed_layout (sample s).1 signed_bounds le_rfl
  rw [signed_values] at h
  apply h.result
  intro u fr out
  refine ⟨signed_fields ▸ out.1.fields, ?_, ?_⟩
  · rw [fr 282 (by rw [mem_writes,count]; omega)]
    simp [fixture,Finsupp.update_apply]
  · rw [signed_layout.decoder fr 229 (by decide) (by decide)]
    simp [fixture,Finsupp.update_apply]

/-- Use the last available word in both reservations as the allowed endpoint.
The test remains parametric in all prior RAM contents and the caller program. -/
theorem signed_wire {P : Program} {x : State} (s : Memory) (mem : x.mem = fixture s)
    (live : x.halted = false) (here : At P x.pc (wireCode x.pc)) :
    ∃ y k, run P k x = PMF.pure y ∧ y.pc = x.pc+125 ∧ y.halted = false ∧
      k ≤ wireTicks 3 2 3 ∧ WordsAt y.mem 268 expected ∧
      Install.Source 282 (Spec.svpBits answer) y.mem ∧
      (∀ j ≤ k, ∀ v ∈ (run P j x).support, v.mem 220 = s 220 ∧ v.mem 619 = s 619) := by
  have enc : OutStream.Layout testWindow false 268 282 (count 3 2) (width 3 2 3) :=
    ⟨by decide,by decide,by decide,by decide,apart_disjoint (.inl le_rfl)⟩
  have inp := (sample s).1
  have dest := (sample s).2
  rw [← mem] at inp dest
  obtain ⟨y,k,ret,res⟩ := wire_placed (d := 282) signed_layout inp (rational_rep left (by decide : (0:ℤ)<6))
    signed_bounds le_rfl dest enc live here
  rw [signed_values] at ret res
  refine ⟨y,k,ret.law,ret.pc,ret.live,ret.steps,signed_fields ▸ res.output.fields,
    res.source,?_⟩
  have len : 1+(Spec.svpBits answer).length ≤ 337 := res.fits
  intro j hj v hv
  have fr := ret.frame_at hj hv
  constructor
  · rw [fr 220 (by rw [wire_mem]; omega),mem]
    simp [fixture,Finsupp.update_apply]
  · rw [fr 619 (by rw [wire_mem,count]; omega),mem]
    simp [fixture,Finsupp.update_apply]

#print axioms no_columns
#print axioms no_rows
#print axioms signed_run
#print axioms signed_wire

end Boundary

end CVPRelease.QueryRAM
