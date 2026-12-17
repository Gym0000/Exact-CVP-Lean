import ExactCVP.ReleaseAppendRootsBoundary

/-! # A dirty heap with two different sources and one shared scratch arena -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Tests
open Forest (Tree roots)
open RouteKeysRAM.Tests (sentinel)
open LayerInit.Tests (initial caller)
open PeelRAM (answer)

/-- Six root occurrences from five inputs, with a spare seventh slot. -/
def first : Source :=
  { PeelRAM.Tests.burst with paths := 300, mat := 300, src := 305, p := 322 }

/-- A middle pass followed by two order-sensitive signed roots. -/
def second : Source :=
  { PeelRAM.Tests.mixed with paths := 310, mat := 310, src := 316, p := 322 }

def tree₁ : Tree 1 := .mk first 7
def tree₂ : Tree 1 := .mk second 3
def trees : List (Tree 1) := [tree₁,tree₂]
def prior : List (Vec 1) := [fun _ => 42, fun _ => -9]

def cell (q : ℕ) : ℤ :=
  if q = 117 then 2 else if q = 118 then 280 else if q = 119 then 2
  else if q < 260 then sentinel
  else if h : q-260 < 20 then (trees.flatMap Tree.header).get ⟨q-260,h⟩
  else if q = 280 then 42 else if q = 281 then -9
  else if q < 300 then sentinel
  else if h : q-300 < 5 then PeelRAM.Tests.burstR ⟨q-300,h⟩
  else if h : q-305 < 5 then PeelRAM.Tests.burstX ⟨q-305,h⟩
  else if h : q-310 < 6 then PeelRAM.Tests.mixedR ⟨q-310,h⟩
  else if h : q-316 < 6 then PeelRAM.Tests.mixedX ⟨q-316,h⟩
  else sentinel

noncomputable def memory : Mem :=
  Finsupp.onFinset (Finset.range 700) (fun q => if q < 700 then cell q else 0)
    (by intro q h; rw [Finset.mem_range]; by_contra hn; simp [hn] at h)

theorem dirty :
    memory 20 = sentinel ∧ memory 110 = sentinel ∧ memory 116 = sentinel ∧
    memory 212 = sentinel ∧ memory 256 = sentinel ∧ memory 282 = sentinel ∧
    memory 290 = sentinel ∧ memory 322 = sentinel := by
  simp only [memory,Finsupp.onFinset_apply]
  decide

theorem first_resident : LayerJoin.Resident first.table memory := by
  constructor
  · change ∀ (i : Fin 5) (j : Fin 1), memory (305+i.val*1+j.val) = PeelRAM.Tests.burstX i
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · exact fun i => Fin.elim0 i
  · change ∀ i : Fin 5, memory (300+i.val) = (PeelRAM.Tests.burstR i : ℤ)
    intro i
    fin_cases i <;> rfl

theorem second_resident : LayerJoin.Resident second.table memory := by
  constructor
  · change ∀ (i : Fin 6) (j : Fin 1), memory (316+i.val*1+j.val) = PeelRAM.Tests.mixedX i
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · exact fun i => Fin.elim0 i
  · change ∀ i : Fin 6, memory (310+i.val) = (PeelRAM.Tests.mixedR i : ℤ)
    intro i
    fin_cases i <;> rfl

theorem ready : Forest.Ready 280 prior trees memory := by
  refine ⟨⟨by decide,rfl,rfl,rfl,?_⟩,⟨260,by decide,rfl,?_⟩,?_⟩
  · change WordsAt memory 280 [42,-9]
    rw [wordsAt_cons,wordsAt_cons]
    exact ⟨rfl,rfl,wordsAt_nil _ _⟩
  · intro i
    have h : i.val < 20 := i.isLt
    have hi : 260+i.val < 700 := by omega
    have skip (q : ℕ) (l : q < 260) : 260+i.val ≠ q := by omega
    simp only [memory,Finsupp.onFinset_apply,ite_eq_left hi,cell,
      ite_eq_right (skip 117 (by decide)),ite_eq_right (skip 118 (by decide)),
      ite_eq_right (skip 119 (by decide)),ite_eq_right (show ¬260+i.val < 260 by omega),
      Nat.add_sub_cancel_left,dite_eq_left h]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact first_resident
    · obtain rfl := List.mem_singleton.mp ht
      exact second_resident

theorem layout : Forest.Layout 322 280 prior trees := by
  apply Forest.Layout.from_quota (by decide)
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · change Forest.Region 322 292 first
    have valid : Valid first := by constructor <;> decide
    exact ⟨valid,by decide,le_rfl,
      Below.of_bases (by decide) (by decide) (by decide) (by decide),
      fun _ h => (valid.source h).2⟩
  · obtain rfl := List.mem_singleton.mp ht
    change Forest.Region 322 292 second
    have valid : Valid second := by constructor <;> decide
    exact ⟨valid,by decide,le_rfl,
      Below.of_bases (by decide) (by decide) (by decide) (by decide),
      fun _ h => (valid.source h).2⟩

theorem values :
    cw (prior++roots trees) = [42,-9,-3,-2,-1,-2,-1,0,3,-1] ∧
    (prior++roots trees).length = 10 ∧
    (prior++roots [tree₁]).length = 8 := by
  have one : cw (tree₁.roots) = [-3,-2,-1,-2,-1,0] := PeelRAM.Tests.burst_value.1
  have two : cw (tree₂.roots) = [3,-1] := PeelRAM.Tests.mixed_value.1
  have l1 : (tree₁.roots).length = 6 := PeelRAM.Tests.burst_value.2.1
  have l2 : (tree₂.roots).length = 2 := PeelRAM.Tests.mixed_value.2.1
  have app (xs ys : List (Vec 1)) : cw (xs++ys) = cw xs ++ cw ys := List.flatMap_append
  have both : roots trees = tree₁.roots ++ tree₂.roots := by
    change tree₁.roots ++ (tree₂.roots ++ []) = _
    rw [List.append_nil]
  have early : roots [tree₁] = tree₁.roots := List.append_nil _
  rw [both,early,app,app,one,two]
  simp only [List.length_append,l1,l2]
  exact ⟨rfl,rfl,rfl⟩

#print axioms first_resident
#print axioms second_resident
#print axioms dirty
#print axioms ready
#print axioms layout
#print axioms values

end Tests
end CVPRelease.AppendRoots
