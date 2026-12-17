import ExactCVP.ReleasePivotUse
import ExactCVP.ReleaseFlagLayout
import ExactCVP.ReleasePivotFrontBoundary

/-!
# Paid entry from the returned shortest row to the full suffix pivot

The fixed image starts with seven instructions. They copy 240 and 247 to
200 and 201, compute 202 from 52 and the original length in 50, and publish
the exclusive end in 239. The existing source program starts at entry + 7.
Its scan can then replace 50 by the active length. All four new descriptors
survive that call.

For suffix length r and active length a the vector occupies [F,F+a) and
the completion occupies [F+r,F+r+a²). The block starts at F+r+r² and
has n² words. The unused parts of both reservations and the high tail
remain zero throughout. No workspace beyond the block is needed.

* `runs` is the memory-level composition rule.
* `placed` exposes the two intermediate states and physical step counts.
* `release` takes the raw registers, source row, layout inequalities and
  clean tail. Its `Return` includes the row-major readout, exact trace,
  prefix protection, bill, polynomial bounds and live continuation.
* `polynomial` bounds the cost formulas in the public dimensions, word
  width and bit lengths of the data base and code location.
-/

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

open LinftySVP.Algorithm renaming space → ramSpace

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {P : Prog} {s x y u : RamState} {k j N : ℕ}

/-- One call, including the placement of the original source program,
the scan return and the physical row-major block. The inherited fields
include header preservation, both gaps, the source and the clean tail. -/
structure Return (h : Entry F src w i z s.mem) (P : Prog) (u : RamState)
    (N : ℕ) : Prop extends Result h u.mem where
  stages : ∃ x y k j, N = 7+(k+j) ∧ Placed (s := s) h P x y u k j
  path : Edge.ExactRun (window F (n-i.val) n w) text s.mem u.mem N
    (writes F (n-i.val) n (active z))
  bound : N ≤ ticks n w
  actual : ramRun P N s = PMF.pure u
  pc : u.pc = s.pc + 224
  live : u.halted = false
  resume : ∀ d, ramRun P (N+d) s = ramRun P d u
  dim : u.mem 200 = n
  cut : u.mem 201 = i.val
  dstReg : u.mem 202 = dst F (n-i.val)
  matrix : ∀ a b : Fin n, u.mem ((u.mem 202).toNat + a.val*n + b.val) =
    FlagStep.block i (pivot z) a b
  free : u.mem 239 = u.mem 202 + (n:ℤ)*n
  tail : Guest.Clean (u.mem 239).toNat u.mem
  targets : WritePrefix P s N (writes F (n-i.val) n (active z))
  during : ∀ d ≤ N, ∀ v ∈ (ramRun P d s).support,
    v.halted = false ∧ SameOutside (writes F (n-i.val) n (active z)) s.mem v.mem ∧
    Kept h v.mem ∧ v.time ≤ u.time ∧ v.peak ≤ u.peak
  bill : DenomRAM.Billed P s u N
  bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s N
    (stop F (n-i.val) n) (operandWidth F n w s.pc)
  operands : AtSteps P N s (fun m op =>
    ∀ a ∈ LinftySVP.Layered.operands m op, ramBits a ≤ fee F n w s.pc)
  words : ∀ d ≤ N, ∀ v ∈ (ramRun P d s).support, ∀ a,
    v.mem a = s.mem a ∨ ramBits (v.mem a) ≤ fee F n w s.pc
  time : u.time ≤ s.time + fee F n w s.pc
  peak : u.peak ≤ max s.peak (ramSpace s.mem + 2*fee F n w s.pc)
  well : LinftySVP.Algorithm.WellFormed u

variable {h : Entry F src w i z s.mem}

theorem Placed.returned (call : Placed (s := s) h P x y u k j) :
    Return (s := s) h P u (7+(k+j)) := by
  have post := call.whole.placed.result
  obtain ⟨dim,cut,dest,_,_,_,table,free,clean⟩ := post.read
  exact ⟨post,⟨x,y,k,j,rfl,call⟩,call.path,call.whole.bound,call.whole.actual,
    call.pc,call.whole.placed.live,call.resume,dim,cut,dest,table,free,clean,
    call.whole.placed.targets,fun _ le _ mem => call.during le mem,call.bill,call.bounds,
    call.operands_bound,fun _ le _ mem => call.words le mem,call.time_bound,
    call.peak.1,call.peak.2⟩

/-- The composable run, write prefix and final frame specialize to
the very same clock N and the final memory of this caller. -/
theorem Return.trace (ret : Return (s := s) h P u N) :
    Runs (window F (n-i.val) n w) text s.mem N (writes F (n-i.val) n (active z))
      (fun m => m = u.mem ∧ Result h m) ∧
    PrefixIn text s.mem N (writes F (n-i.val) n (active z)) ∧
    SameOutside (writes F (n-i.val) n (active z)) s.mem u.mem :=
  ⟨ret.path.runs ⟨rfl,ret.toResult⟩,ret.path.writes,ret.path.frame⟩

/-- Reuse the suffix as a placed source call from the precise state
after seven steps. The suffix charge and its return use the same host. -/
theorem Return.handoff (ret : Return (s := s) h P u N) :
    ∃ x l, N = 7+l ∧ ramRun P 7 s = PMF.pure x ∧ x.pc = s.pc+7 ∧
      x.halted = false ∧ At P x.pc (PivotUse.sourceProgram x.pc) ∧ Ready h x.mem ∧
      PivotUse.Returned (window F (n-i.val) n w) P x u PivotUse.sourceText l
        (PivotUse.scanTicks z + PivotUse.blockTicks n) (sourceWrites F (n-i.val) n (active z))
        (PivotUse.Materialized h.c5 (dst F (n-i.val))) := by
  obtain ⟨x,y,k,j,rfl,call⟩ := ret.stages
  have tail := call.source
  obtain ⟨v,hv⟩ := GramRAM.place (post := PivotUse.Materialized h.c5 (dst F (n-i.val)))
    tail.path ret.out call.setup.live tail.here
  have law := ret.actual
  rw [LinftySVP.Algorithm.run_add,call.setup.run_eq,PMF.pure_bind] at law
  have mem : v ∈ (ramRun P (k+j) x).support := by rw [hv.run_eq]; simp
  rw [law,PMF.mem_support_pure_iff] at mem
  subst v
  exact ⟨x,k+j,rfl,call.setup.run_eq,call.setup.pc,call.setup.live,tail.here,call.setup.result,
    Link.returned hv tail.path.writes (Nat.add_le_add tail.bound tail.writer.bound)⟩

/-- Public entry. The cut supplies positivity of n. Only the two indicated
fields of the caller header are read. The placement may have arbitrary
code before and after the fragment. -/
theorem release (hz : z ≠ 0) (fits : ∀ a, (z a).natAbs.size ≤ w)
    (rank : s.mem 240 = n) (cut : s.mem 247 = i.val)
    (len : s.mem 50 = (n-i.val : ℕ)) (vec : s.mem 51 = F)
    (mat : s.mem 52 = (F+(n-i.val) : ℕ)) (ptr : s.mem 53 = src)
    (above : 258 ≤ src) (sep : src + (n-i.val) ≤ F)
    (row : Edge.RowAt s.mem src z) (clean : Guest.Clean F s.mem)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let h : Entry F src w i z s.mem :=
      ⟨hz,fits,rank,cut,len,vec,mat,ptr,above,sep,row,clean⟩
    ∃ u N, Return (s := s) h P u N := by
  intro input
  obtain ⟨x,y,u,k,j,call⟩ := placed input live here
  exact ⟨u,_,call.returned⟩

namespace Boundary

def last : Fin 3 := ⟨2,by decide⟩
def minusOne : Fin (3-last.val) → ℤ := fun _ => -1

/-- Last cut, exact one-bit width and zero recorded peak. The block
contains nine words even though C5 needs just one matrix cell. -/
theorem last_cut (m : Mem) :
    let s : RamState := ⟨0,header (m.update 258 (-1)) 3 2 1 259 258,false,0,0⟩
    ∃ u N, ramRun (program 0) N s = PMF.pure u ∧ u.pc = 224 ∧
      u.mem 202 = 261 ∧ u.mem 239 = 270 ∧ Guest.Clean 270 u.mem ∧
      Edge.TableAt u.mem 261 (![![1,0,0],![0,1,0],![0,0,-1]] : Matrix (Fin 3) (Fin 3) ℤ) ∧
      ramSpace u.mem ≤ u.peak ∧ u.peak ≤ ramSpace s.mem + 2*fee 259 3 1 0 := by
  intro s
  have entry : Entry 259 258 1 last minusOne s.mem := by
    refine ⟨?_,fun _ => (by decide : (1 : ℕ).size ≤ 1),?_,?_,?_,?_,?_,?_,by decide,by decide,?_,
      clean _ _ _ _ _ _⟩
    · intro eq
      exact (by decide : minusOne ⟨0,by decide⟩ ≠ 0) (congrFun eq ⟨0,by decide⟩)
    all_goals try intro a; fin_cases a
    all_goals simp [s,header,Finsupp.update_apply,last,minusOne]
  obtain ⟨u,N,out⟩ := release (s := s) (i := last) (P := program 0)
    entry.nonzero entry.fits entry.rank entry.cut entry.len entry.vec entry.mat entry.ptr
    entry.above entry.sep entry.row entry.clean rfl (At.self _)
  have eq : FlagStep.block last (pivot minusOne) =
      (![![1,0,0],![0,1,0],![0,0,-1]] : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  have table := out.out.stored
  rw [eq] at table
  exact ⟨u,N,out.actual,out.pc,out.dstReg,out.next,out.clean,table,out.well,
    out.peak.trans (max_le (Nat.zero_le _) le_rfl)⟩

end Boundary

#print axioms setupOps
#print axioms setupText
#print axioms text
#print axioms program
#print axioms coinFree
#print axioms setup_exact
#print axioms block_layout
#print axioms prepare
#print axioms runs
#print axioms kept
#print axioms Kept.flag
#print axioms Result.read
#print axioms source_placed
#print axioms placed
#print axioms Placed.bill
#print axioms Placed.growth
#print axioms polynomial
#print axioms Placed.returned
#print axioms Return.trace
#print axioms Return.handoff
#print axioms release
#print axioms Boundary.singleton
#print axioms Boundary.shortened
#print axioms Boundary.full_active
#print axioms Boundary.last_cut

end CVPRelease.PivotFront
