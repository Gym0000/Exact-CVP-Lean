import ExactCVP.ReleasePivotFrontPoly

/-! # Boundary executions on physical source rows -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open Pivot (active pivot)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

namespace Boundary

/-- Arbitrary low words, including old output descriptors, and exactly
the required clean tail. The source row is supplied by each test. -/
noncomputable def header (s : Mem) (n i r F src : ℕ) : Mem :=
  let v := ((s.update 240 n).update 247 i).update 50 r
  let t := ((v.update 51 F).update 52 (F+r : ℕ)).update 53 src
  t.filter (· < F)

theorem clean (s : Mem) (n i r F src : ℕ) : Guest.Clean F (header s n i r F src) := by
  intro a ha
  simp [header,not_lt.mpr ha]

open PivotUse.Boundary (first single)

noncomputable def one (s : Mem) := header (s.update 258 (-6)) 1 0 1 259 258

theorem single_entry (s : Mem) : Entry 259 258 3 first single (one s) := by
  refine ⟨PivotUse.Boundary.negative,fun _ => (by decide : (6 : ℕ).size ≤ 3),?_,?_,?_,?_,?_,?_,by decide,by decide,?_,
    clean _ _ _ _ _ _⟩
  all_goals try intro j; fin_cases j
  all_goals simp [one,header,Finsupp.update_apply,first,single]

/-- Minimal rank and first possible source, relocated to PC 17 with a
random instruction immediately following the return. -/
theorem singleton (s : Mem) (time peak : ℕ) (rest : Prog) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++
      (program 17 ++ (.randBit 240 :: rest))
    let x : RamState := ⟨17,one s,false,time,peak⟩
    ∃ a u N, ramRun P 7 x = PMF.pure a ∧ a.pc = 24 ∧
      a.mem 200 = 1 ∧ a.mem 201 = 0 ∧ a.mem 202 = 261 ∧ a.mem 239 = 262 ∧
      ramRun P N x = PMF.pure u ∧ u.pc = 241 ∧ u.halted = false ∧
      u.mem 240 = 1 ∧ u.mem 258 = -6 ∧ u.mem 261 = -1 ∧ u.mem 239 = 262 ∧
      Guest.Clean 262 u.mem ∧ u.time ≤ time + fee 259 1 3 17 ∧
      u.peak ≤ max peak (LinftySVP.Algorithm.space (one s) + 2*fee 259 1 3 17) ∧
      ∀ d, ramRun P (N+d) x = ramRun P d u := by
  intro P x
  have here : At P 17 (program 17) := (At.self P).right.left
  obtain ⟨a,b,u,k,j,call⟩ := placed (s := x) (single_entry s) rfl here
  have setup := call.setup.result
  have out := call.whole.placed.result
  have val : FlagStep.block first (pivot single) 0 0 = -1 := by decide +kernel
  exact ⟨a,u,_,call.setup.run_eq,call.setup.pc,setup.header.dim,setup.header.cut,
    setup.header.dst,setup.next,call.whole.actual,call.pc,call.whole.placed.live,
    (out.header _ le_rfl (by decide)).trans (single_entry s).rank,
    out.row ⟨0,by decide⟩,(out.out.stored 0 0).trans val,out.next,out.clean,
    call.time_bound,call.peak.1,call.resume⟩

open PivotUse.Boundary (cut z expected)

noncomputable def short (s : Mem) :=
  header ((((s.update 258 2).update 259 3).update 260 (-1)).update 261 0) 5 1 4 262 258

theorem short_entry (s : Mem) : Entry 262 258 2 cut z (short s) := by
  refine ⟨PivotUse.Boundary.nonzero,?_,?_,?_,?_,?_,?_,?_,by decide,by decide,?_,clean _ _ _ _ _ _⟩
  · intro a
    fin_cases a <;> decide +kernel
  all_goals try intro j; fin_cases j
  all_goals simp [short,header,Finsupp.update_apply,cut,z]

/-- Active length three inside a suffix of length four. Both unused
regions are untouched, with identity coordinates on both sides. -/
theorem shortened (s : Mem) :
    Runs (window 262 4 5 2) text (short s) (ticks 5 2) (writes 262 4 5 3) (fun u =>
      u 50 = 3 ∧ u 51 = 262 ∧ u 52 = 266 ∧ u 53 = 258 ∧ u 202 = 282 ∧
      u 265 = 0 ∧ (∀ a, 275 ≤ a → a < 282 → u a = 0) ∧
      Edge.TableAt u 282 expected ∧ u 239 = 307 ∧ Guest.Clean 307 u ∧
      u 257 = s 257 ∧ u 255 = s 255) := by
  rw [← PivotUse.Boundary.cutoff]
  apply (runs (short_entry s)).result
  intro u _ out
  have table := out.out.stored
  rw [PivotUse.Boundary.block_eq] at table
  refine ⟨out.out.ports.rank,out.out.ports.vector,out.out.ports.matrix,out.ptr,out.out.header.dst,
    out.vecGap _ ?_ (by decide),fun a lo hi => out.matGap a ?_ hi,table,out.next,out.clean,
    (out.below _ le_rfl (by decide)).trans ?_,(out.header _ (by decide) (by decide)).trans ?_⟩
  · rw [PivotUse.Boundary.cutoff]
  · rw [PivotUse.Boundary.cutoff]
    exact lo
  all_goals simp [short,header,Finsupp.update_apply]

def zeroCut : Fin 2 := ⟨0,by decide⟩
def pair : Fin (2-zeroCut.val) → ℤ := ![6,-4]

noncomputable def full (s : Mem) :=
  header ((s.update 300 6).update 301 (-4)) 2 0 2 311 300

theorem full_entry (s : Mem) : Entry 311 300 3 zeroCut pair (full s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by decide,by decide,?_,clean _ _ _ _ _ _⟩
  · intro eq
    exact (by decide : pair ⟨0,by decide⟩ ≠ 0) (congrFun eq ⟨0,by decide⟩)
  · intro a
    fin_cases a <;> decide +kernel
  all_goals try intro j; fin_cases j
  all_goals simp [full,header,Finsupp.update_apply,zeroCut,pair]

/-- Full active length, a gap after the input, and a nonprimitive signed row.
The last C5 word is immediately before the first output word. -/
theorem full_active (s : Mem) :
    Runs (window 311 2 2 3) text (full s) (ticks 2 3) (writes 311 2 2 2) (fun u =>
      u 50 = 2 ∧ u 202 = 317 ∧ u 317 = 3 ∧ u 318 = -1 ∧ u 319 = -2 ∧ u 320 = 1 ∧
      u 310 = s 310 ∧ u 239 = 321 ∧ Guest.Clean 321 u) := by
  have all : active pair = 2 := by decide +kernel
  have path := runs (full_entry s)
  rw [all] at path
  apply path.result
  intro u _ out
  have cell := out.out.stored
  refine ⟨out.out.ports.rank.trans (by rw [all]; rfl),out.out.header.dst,
    (cell 0 0).trans ?_,(cell 0 1).trans ?_,(cell 1 0).trans ?_,(cell 1 1).trans ?_,
    (out.below _ (by decide) (by decide)).trans ?_,out.next,out.clean⟩
  all_goals first | decide +kernel | simp [full,header,Finsupp.update_apply]

#print axioms singleton
#print axioms shortened
#print axioms full_active

end Boundary
end CVPRelease.PivotFront
