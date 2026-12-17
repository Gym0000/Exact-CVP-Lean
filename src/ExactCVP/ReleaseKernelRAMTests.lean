import ExactCVP.ReleaseKernelRAMCases

/-! # Kernel-checked boundary cases and concrete row-major words -/

namespace CVPRelease.KernelRAM.Tests

open LinftySVP.Algorithm (Memory)
open LinftySVP.Layered.Main
open GDD.External.GFH (Residues)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {s : Memory} {p q : ℕ}

def blocked : Residues 3 6 := fun i =>
  if i.val = 0 then (⟨0, by decide⟩ : Fin 6)
  else if i.val = 1 then (⟨2, by decide⟩ : Fin 6)
  else (⟨1, by decide⟩ : Fin 6)

/-- The nonunit 2 is selected before the later unit 1. -/
theorem first_nonunit :
    choice blocked = (1,2) ∧ (blocked 2).val.gcd 6 = 1 ∧ (change blocked).isSome = false := by
  decide +kernel

theorem first_nonunit_machine (l : Layout W p q 3) (h : Input p q blocked s)
    (hw : width (6 : ℕ).size ≤ W.width) :
    Runs W code s (selectTicks 3 (6 : ℕ).size + 4) scratch (fun u => u 227 = 0) := by
  apply reject_run l h hw
  simpa using first_nonunit.2.2

theorem all_zero :
    (change (fun _ : Fin 2 => (0 : ZMod 6))).map zm = some [1,0,0,1] := by decide +kernel

theorem rank_zero :
    (change (fun _ : Fin 0 => (0 : ZMod 1))).isSome = false := by decide +kernel

theorem modulus_one :
    (change (fun _ : Fin 2 => (0 : ZMod 1))).map zm = some [1,0,0,1] := by decide +kernel

theorem trivial_prime :
    (change (fun _ : Fin 1 => (1 : ZMod 2))).map zm = some [2] := by decide +kernel

theorem prime_two :
    (change (fun _ : Fin 2 => (1 : ZMod 2))).map zm = some [2,1,0,1] := by decide +kernel

def negative : Residues 3 5 := fun i =>
  if i.val = 0 then (⟨0, by decide⟩ : Fin 5)
  else if i.val = 1 then (⟨2, by decide⟩ : Fin 5)
  else (⟨4, by decide⟩ : Fin 5)

def composite : Residues 3 12 := fun i =>
  if i.val = 0 then (⟨0, by decide⟩ : Fin 12)
  else if i.val = 1 then (⟨5, by decide⟩ : Fin 12)
  else (⟨3, by decide⟩ : Fin 12)

theorem negative_coefficient :
    Nat.gcdA 2 5 = -2 ∧ (change negative).map zm = some [1,0,0, 0,5,3, 0,0,1] := by
  decide +kernel

theorem composite_unit :
    Nat.gcdA 5 12 = 5 ∧ (change composite).map zm = some [1,0,0, 0,12,9, 0,0,1] := by
  decide +kernel

theorem words_test {n P : ℕ} [NeZero P] {z : Residues n P} {xs : List ℤ}
    (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width)
    (eq : (change z).map zm = some xs) :
    Runs W code s (ticks n P.size) (writes q n) (fun u => u 227 = 1 ∧ WordsAt u q xs) := by
  obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact (accept_matrix l h hw ok).result fun _ _ out => ⟨out.1,out.2.2⟩

theorem composite_machine (l : Layout W p q 3) (h : Input p q composite s)
    (hw : width (12 : ℕ).size ≤ W.width) :
    Runs W code s (ticks 3 (12 : ℕ).size) (writes q 3)
      (fun u => u 227 = 1 ∧ WordsAt u q [1,0,0, 0,12,9, 0,0,1]) :=
  words_test l h hw composite_unit.2

theorem all_zero_machine (l : Layout W p q 2) (h : Input p q (fun _ : Fin 2 => (0 : ZMod 6)) s)
    (hw : width (6 : ℕ).size ≤ W.width) :
    Runs W code s (ticks 2 (6 : ℕ).size) (writes q 2)
      (fun u => u 227 = 1 ∧ WordsAt u q [1,0,0,1]) :=
  words_test l h hw all_zero

theorem prime_machine (l : Layout W p q 2) (h : Input p q (fun _ : Fin 2 => (1 : ZMod 2)) s)
    (hw : width (2 : ℕ).size ≤ W.width) :
    Runs W code s (ticks 2 (2 : ℕ).size) (writes q 2)
      (fun u => u 227 = 1 ∧ WordsAt u q [2,1,0,1]) :=
  words_test l h hw prime_two

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured (At)

/-- The destination precedes the source and the source ends exactly at
the window limit. All other words, including the old flag, are arbitrary.
Execution starts nine instructions into the caller with nonzero time. -/
theorem adjacent_reject (dirty : Memory) :
    let m := ((((((dirty.update 210 3).update 221 6).update 225 267).update 226 258).update
      267 0).update 268 2).update 269 1
    let t : State := ⟨9,m,false,17,0⟩
    let B : Program := List.replicate 9 .halt ++ program 9
    ∃ v k, run B k t = PMF.pure v ∧ v.pc = 106 ∧ v.mem 227 = 0 ∧
      (∀ a ∈ rg 258 9, v.mem a = dirty a) ∧ RejectAccess B t k 267 258 3 := by
  intro m t B
  let W : Window := ⟨258,270,11,by decide⟩
  have l : Layout W 267 258 3 := by
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
    apply Finset.disjoint_left.mpr
    simp only [mem_rg]
    omega
  have h : Input 267 258 blocked t.mem := by
    constructor
    · simp [t,m,Finsupp.update_apply]
    · simp [t,m,Finsupp.update_apply]
    · simp [t,m,Finsupp.update_apply]
    · simp [t,m,Finsupp.update_apply]
    · intro i
      fin_cases i <;> simp [t,m,Finsupp.update_apply,blocked] <;> rfl
  have loc : At B t.pc (program t.pc) := by
    intro i _
    unfold B
    rw [List.getElem?_append_right (by simp [t])]
    simp [t]
  obtain ⟨v,k,ret⟩ := placed (L := 106) l h (by decide +kernel) rfl loc le_rfl
  have bad : change blocked = none := by simpa using first_nonunit.2.2
  have flag := ret.output
  rw [bad] at flag
  refine ⟨v,k,ret.execution,ret.pc,flag,?_,ret.rejected bad⟩
  intro a ha
  rw [mem_rg] at ha
  have fr := ret.frame k le_rfl v (by rw [ret.execution,PMF.mem_support_pure_iff])
  rw [bad] at fr
  have eq := fr a (by change a ∉ scratch; rw [mem_scratch]; omega)
  rw [eq]
  simp (disch := omega) [t,m,Finsupp.update_apply,ite_eq_right]

#print axioms blocked
#print axioms negative
#print axioms composite
#print axioms first_nonunit
#print axioms first_nonunit_machine
#print axioms all_zero
#print axioms rank_zero
#print axioms modulus_one
#print axioms trivial_prime
#print axioms prime_two
#print axioms negative_coefficient
#print axioms composite_unit
#print axioms composite_machine
#print axioms all_zero_machine
#print axioms prime_machine
#print axioms adjacent_reject

end CVPRelease.KernelRAM.Tests
