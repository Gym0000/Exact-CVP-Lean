import ExactCVP.ReleaseAppendRootsInvariant

/-! # Summing actual lengths and bounding the whole loop -/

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

namespace Forest

open PeelRAM (answer firstFree)

variable {n base floor old q : ℕ} {xs : List (Vec n)} {ts : List (Tree n)} {t : Tree n}

noncomputable def Tree.window (t : Tree n) (old left : ℕ) :=
  combinedWindow t.source t.quota old left

noncomputable def Tree.bound (t : Tree n) :=
  peelTicks t.source t.quota + ticks (t.roots.length*n)

noncomputable def Tree.changes (t : Tree n) (base old : ℕ) :=
  prepWrites ∪ (PeelRAM.writes t.source t.quota ∪
    writes (base+old*n) (t.roots.length*n))

/-- A single common envelope obtained by taking maxima, with no charge
proportional to an address or a numerical quota. -/
noncomputable def envelope : List (Tree n) → ℕ → Window
  | [], _ => ⟨258,257,0,by decide⟩
  | t::ts, old =>
    let first := t.window old ts.length
    let rest := envelope ts (old+t.roots.length)
    ⟨258,max first.hi rest.hi,max first.width rest.width,by decide⟩

noncomputable def touched (base : ℕ) : List (Tree n) → ℕ → Finset ℕ
  | [], _ => {ctl}
  | t::ts, old => t.changes base old ∪ touched base ts (old+t.roots.length)

noncomputable def budget (ts : List (Tree n)) :=
  ts.foldr (fun t k => 1 + (24+t.bound) + 2 + k) 3

noncomputable def time (ts : List (Tree n)) (old pc : ℕ) :=
  (envelope ts old).unit (pc+993) * budget ts

theorem budget_eq (ts : List (Tree n)) :
    budget ts = 3 + 40*ts.length +
      (ts.map fun t => peelTicks t.source t.quota).sum + 8*((roots ts).length*n) := by
  induction ts with
  | nil => simp [budget,roots]
  | cons t ts ih =>
    change 1 + (24+t.bound) + 2 + budget ts = _
    rw [Tree.bound,ticks_eq,ih,roots_cons,List.length_append,Nat.add_mul _ _ n,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem control_mem (base old : ℕ) (ts : List (Tree n)) : ctl ∈ touched base ts old := by
  induction ts generalizing old with
  | nil => rw [touched]; exact Finset.mem_singleton_self _
  | cons t ts ih =>
    rw [touched]
    exact Finset.mem_union_right _ (ih _)

theorem Tree.high (hi : 256 < q) (hit : q ∈ t.changes base old) :
    (t.source.p ≤ q ∧ q < firstFree t.source t.quota) ∨
      (base+old*n ≤ q ∧ q < base+old*n+t.roots.length*n) := by
  rcases Finset.mem_union.mp hit with prep | rest
  · have := prep_low prep
    omega
  rcases Finset.mem_union.mp rest with peel | copy
  · exact .inl (PeelRAM.writes_high hi peel)
  · rw [mem_writes] at copy
    omega

theorem Tree.saves_base (t : Tree n) (valid : Valid t.source) (high : 258 ≤ t.source.p)
    (lo : 256 < base) (old : ℕ) : 118 ∉ t.changes base old := by
  rw [Tree.changes,Finset.mem_union,Finset.mem_union,not_or,not_or]
  refine ⟨fun hit => absurd (prep_low hit) (by decide),
    PeelRAM.writes_fixed valid high (by unfold PeelRAM.fixed; decide),?_⟩
  rw [mem_writes]
  omega

theorem saves_base (h : Layout floor base xs ts) (lo : 256 < base) :
    118 ∉ touched base ts xs.length := by
  induction ts generalizing xs with
  | nil => rw [touched,Finset.mem_singleton]; decide
  | cons t ts ih =>
    have r := h.regions t List.mem_cons_self
    have rest := ih h.tail
    rw [List.length_append] at rest
    rw [touched,Finset.mem_union,not_or]
    exact ⟨t.saves_base r.valid r.high lo _,rest⟩

/-- Across all iterations even transient high writes miss the old prefix,
unfilled suffix, input arrays, descriptors and the end of the arena. -/
theorem high_frame (h : Layout floor base xs ts) (hi : 256 < q)
    (hit : q ∈ touched base ts xs.length) :
    (cursor base xs ≤ q ∧ q < finish base xs ts) ∨
    (floor ≤ q ∧ q < (envelope ts xs.length).hi) := by
  induction ts generalizing xs with
  | nil =>
    rw [touched,Finset.mem_singleton,show ctl = 256 from rfl] at hit
    omega
  | cons t ts ih =>
    have r := h.regions t List.mem_cons_self
    have first : firstFree t.source t.quota ≤ (envelope (t::ts) xs.length).hi := by
      rw [envelope]; exact le_max_left ..
    have rest : (envelope ts (xs++t.roots).length).hi ≤ (envelope (t::ts) xs.length).hi := by
      rw [List.length_append,envelope]; exact le_max_right ..
    rw [touched] at hit
    rw [finish_cons]
    rcases Finset.mem_union.mp hit with head | tail
    · rcases Tree.high hi head with work | copy
      · exact .inr ⟨r.starts.trans work.1,work.2.trans_le first⟩
      · refine .inl ⟨copy.1,lt_of_lt_of_le ?_ (cursor_le ..)⟩
        rw [cursor_append]
        exact copy.2
    · rw [← List.length_append] at tail
      rcases ih h.tail tail with copy | work
      · have le := copy.1
        rw [cursor_append] at le
        exact .inl ⟨(Nat.le_add_right ..).trans le,copy.2⟩
      · exact .inr ⟨work.1,work.2.trans_le rest⟩

#print axioms Tree.saves_base
#print axioms budget_eq
#print axioms control_mem
#print axioms Tree.high
#print axioms saves_base
#print axioms high_frame

end Forest
end CVPRelease.AppendRoots
