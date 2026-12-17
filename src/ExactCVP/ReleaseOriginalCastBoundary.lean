import ExactCVP.ReleaseOriginalCastCompose
import ExactCVP.ReleaseOriginalCastSwitch
import ExactCVP.ReleaseOriginalCastResident

/-!
# Relocation, an empty bank and a singleton of stride zero

The two child banks in the rectangular test have identical payloads.
Their physical counts still select different switch arms.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis)
open SpineLaw (Rows rank)
open FlagImage (Stage)
open RecPlan (fair)

theorem embedded (before after : Program) :
    Guest.Placed (before ++ LayerTables.original before.length ++ after)
      before.length (LayerTables.original before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

/-- Every input has a live instance, with no restriction on the dirty
memory, saved word, prior clock, prior peak or enclosing instructions. -/
theorem relocated {m n d : ℕ} (hn : 0 < n) (hd : 15*d ≤ n)
    (B : Basis m n) (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (q : ℚ)
    (a : ℕ) (C : Rows (rank B q)) (p : PickScan.Fraction)
    (num : 0 < p.num) (den : 0 < p.den) (value : (p.num:ℚ)/p.den = q)
    (old : Memory) (before after : Program) (time peak : ℕ) :
    let g := above old
    let G := g + (n+1)*m
    let ch := G + CacheRAM.cells n
    let f := ch + C.length*rank B q
    let P := before ++ LayerTables.original before.length ++ after
    ∃ s : State, s.pc = before.length ∧ s.time = time ∧ s.peak = peak ∧
      ∃ h : Input B t q d a f g ch G C s, ∃ μ,
        Stage P s (price hd h P) (law hd B t q a C) (Output hd B t q a f C s) μ ∧
        μ.map (fun y => AppendRoots.readback n y.state.mem) = law hd B t q a C ∧
        ∀ y ∈ μ.support, y.state.mem 148 = old 148 ∧
          (∀ i, 257 ≤ i → i < g → y.state.mem i = old i) := by
  intro g G ch f P
  obtain ⟨v,input,eq,kept,_⟩ := realize B t q d a C p num den value old before.length time peak
  obtain ⟨μ,st,read⟩ := execute hn hd full input (embedded before after)
  refine ⟨_,rfl,rfl,rfl,input,μ,st,read,?_⟩
  intro y hy
  have out := (st.post y hy).1
  have lo : g ≤ f := (Nat.le_add_right g ((n+1)*m)).trans
    ((Nat.le_add_right G (CacheRAM.cells n)).trans (Nat.le_add_right ..))
  exact ⟨out.saved.trans eq,fun i hi lt =>
    (out.prior i hi (lt.trans_le lo)).trans (kept i hi lt)⟩

namespace Boundary

def sample : Basis 2 1 := fun i _ => if i.val = 0 then 1 else 0

theorem full : LinearIndependent ℚ sample.col := by
  rw [linearIndependent_unique_iff]
  intro eq
  exact (show sample.col default 0 ≠ 0 by decide) (congrFun eq 0)

def terminal : Rows (rank sample 1) := [fun _ => 0]

theorem selected :
    (Projector.step sample 1 1).index = 1 ∧ (Projector.step sample 1 1).cut.val = 1 ∧
    rank sample 1 = 0 ∧ ForestInput.count 1 4 = 224 := by
  decide

theorem same_payload :
    bank sample 0 1 [] = bank sample 0 1 terminal ∧
      (child (widen (d := 0) (n := 1) (by decide)) sample 1 []).length = 0 ∧
      (child (widen (d := 0) (n := 1) (by decide)) sample 1 terminal).length = 1 := by
  have empty : RSA.RAM.Lib.cw terminal = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [AppendRoots.cw_size,show terminal.length = 1 from rfl,one_mul]
    exact selected.2.2.1
  rw [bank,bank,empty,child_length,child_length]
  exact ⟨rfl,rfl,rfl⟩

theorem zero_depth {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (a : ℕ) :
    (RecPlan.build fair n (6+Regime.logarithm n) B t q).bind
        (law (d := 0) (by simp) B t q a) =
      GeneralForest.run fair 0 B t q a (ForestInput.count n 4) 6 :=
  bind_eq _ _ _ _ _

theorem no_tail {m d : ℕ} (B : Basis m (15*d)) (t : Fin m → ℚ) (q : ℚ) (a : ℕ) :
    (RecPlan.build fair (15*d) (6+Regime.logarithm (15*d)) B t q).bind
        (law (d := d) le_rfl B t q a) =
      GeneralForest.run fair d B t q a (ForestInput.count (15*d) 4) 6 :=
  bind_eq _ _ _ _ _

theorem small_cut :
    (Projector.step sample (1/16777216) 1).cut.val = 0 ∧ rank sample (1/16777216) = 1 := by
  decide +kernel

theorem built : RecPlan.build fair 1 (6+Regime.logarithm 1) sample 0 1 = PMF.pure terminal := by
  have stop := (Projector.step_none_iff sample 1 1).mpr selected.2.1
  rw [RecPlan.build,RecPlan.grow,stop]
  rfl

theorem terminal_law : law (d := 0) (by decide) sample 0 1 0 terminal =
    GeneralForest.run fair 0 sample 0 1 0 (ForestInput.count 1 4) 6 := by
  have eq := zero_depth sample 0 1 0
  rw [built] at eq
  change (PMF.pure terminal).bind (law (d := 0) (by decide) sample 0 1 0) = _ at eq
  rw [PMF.pure_bind] at eq
  exact eq

def host (after : Program) : Program :=
  List.replicate 37 .halt ++ LayerTables.original 37 ++ after

/-- PC 37, an unreduced seed 6/6 and arbitrary previous memory and counters. -/
def Test (old : Memory) (after : Program) (time peak : ℕ) (C : Rows (rank sample 1))
    (answer : PMF (Rows 1)) : Prop :=
  ∃ (s : State) (f g ch G : ℕ), s.pc = 37 ∧ s.time = time ∧ s.peak = peak ∧
    ∃ h : Input sample 0 1 0 0 f g ch G C s, ∃ μ,
      Stage (host after) s (price (by decide) h (host after)) answer
        (Output (d := 0) (by decide) sample 0 1 0 f C s) μ ∧
      μ.map (fun y => AppendRoots.readback 1 y.state.mem) = answer ∧
      ∀ y ∈ μ.support, y.state.pc = 4115 ∧ y.state.mem 148 = old 148 ∧
        y.state.mem 150 = (C.length:ℤ) ∧ Guest.Clean (y.state.mem 113).toNat y.state.mem

theorem test (old : Memory) (after : Program) (time peak : ℕ) (C : Rows (rank sample 1)) :
    Test old after time peak C (law (d := 0) (by decide) sample 0 1 0 C) := by
  obtain ⟨s,pc,clock,prior,h,μ,st,read,kept⟩ :=
    relocated (d := 0) (by decide) (by decide) sample full 0 1 0 C ⟨6,6⟩
      (by decide) (by decide) (by decide +kernel) old (List.replicate 37 .halt) after time peak
  have loc : s.pc = 37 := pc.trans (List.length_replicate ..)
  refine ⟨s,_,_,_,_,loc,clock,prior,h,μ,st,read,?_⟩
  intro y hy
  have out := (st.post y hy).1
  exact ⟨by rw [out.pc,loc],(kept y hy).1,out.count,out.clean⟩

theorem both (old : Memory) (after : Program) (time peak : ℕ) :
    Test old after time peak [] (law (d := 0) (by decide) sample 0 1 0 []) ∧
    Test old after time peak terminal
      (GeneralForest.run fair 0 sample 0 1 0 (ForestInput.count 1 4) 6) := by
  rw [← terminal_law]
  exact ⟨test _ _ _ _ _,test _ _ _ _ _⟩

/-- With a zero cut the child retains the full input rank. The active
branch sees two equal rows and a third row with opposite sign. -/
def repeated : Rows (rank sample (1/16777216)) :=
  [fun _ => -7,fun _ => -7,fun _ => 7]

theorem repeated_words :
    ForestArgs.rowWords (child (widen (d := 0) (n := 1) (by decide))
      sample (1/16777216) repeated) = [-7,-7,7] := by
  rw [child_words]
  have rows (r : ℕ) (hr : r = 1) :
      ForestArgs.rowWords ([fun _ => -7,fun _ => -7,fun _ => 7] : Rows r) = [-7,-7,7] := by
    subst r
    rfl
  exact rows _ small_cut.2

theorem zero_cut (old : Memory) (after : Program) :
    let q : ℚ := 1/16777216
    let answer := law (d := 0) (by decide) sample 0 q 1 repeated
    ∃ (s : State) (f g ch G : ℕ), s.pc = 37 ∧ s.mem 174 = 0 ∧ s.mem 168 = 3 ∧
      ∃ h : Input sample 0 q 0 1 f g ch G repeated s, ∃ μ,
        Stage (host after) s (price (by decide) h (host after)) answer
          (Output (d := 0) (by decide) sample 0 q 1 f repeated s) μ ∧
        μ.map (fun y => AppendRoots.readback 1 y.state.mem) = answer ∧
        ∀ y ∈ μ.support, y.state.mem 150 = 3 ∧ y.state.mem 148 = old 148 := by
  intro q answer
  obtain ⟨s,pc,_,_,h,μ,st,read,kept⟩ :=
    relocated (d := 0) (by decide) (by decide) sample full 0 q 1 repeated ⟨2,33554432⟩
      (by decide) (by decide) (by unfold q; decide +kernel) old (List.replicate 37 .halt)
      after 119 0
  have cutWord : s.mem 174 = 0 := h.atCut.trans (congrArg Nat.cast small_cut.1)
  refine ⟨s,_,_,_,_,pc.trans (List.length_replicate ..),cutWord,h.count,h,μ,st,read,?_⟩
  exact fun y hy => ⟨(st.post y hy).1.count,(kept y hy).1⟩

#print axioms host
#print axioms selected
#print axioms small_cut
#print axioms same_payload
#print axioms built
#print axioms zero_depth
#print axioms no_tail
#print axioms relocated
#print axioms both
#print axioms repeated_words
#print axioms zero_cut
end Boundary
end CVPRelease.OriginalCast
