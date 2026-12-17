import ExactCVP.ReleaseSplitForest
import ExactCVP.ReleaseRouteBatch
import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseFlagStage

/-!
# The physical root law conditioned on the actual stored marks

The same argument works for zero marks, a degenerate matrix and empty
arrival streams. No independence assumption is made on the incoming
rows. The only random instructions of this component draw routing bits.
-/
namespace CVPRelease.TreeLaw
open CVP CVP.IntegerAveraging CVP.BinaryFiber
open GDD.Prob (iidList iidList_zero iidList_succ)
open LinftySVP.Algorithm (Program State)
open FlagImage (Stage)
open RouteBatch (Batch)
open CVPRelease.Flow (Exit)

variable {a : Batch} {P : Program} {s : State} {d m D c : ℕ}

theorem replicate {α : Type} (μ : PMF α) (k : ℕ) :
    (List.replicate k ()).mapM (fun _ => μ) = iidList μ k := by
  induction k with
  | zero => rw [List.replicate_zero,List.mapM_nil,iidList_zero];rfl
  | succ k ih => rw [List.replicate_succ,List.mapM_cons,ih,iidList_succ];rfl

theorem marks (q : EndLeaf.Request d m D c) (k : ℕ) :
    LeafBatch.joint q k =
      iidList ((Poisson.uniform (Front.Bits q.reader.count)).map (q.reader.read q.M)) k := by
  rw [LeafBatch.joint,TapeRAM.tapeLaw_fair,Draw.fairBits_uniform,replicate]
  rfl

theorem zipped (t : a.Tape) :
    PeelRAM.rows (a.source t) =
      (SplitPaths.paths a.l a.j a.u t).zip (List.ofFn a.X) := by
  change List.ofFn (fun i => (a.route t i, a.X i)) =
    ((a.records t).map RouteWord.route).zip (List.ofFn a.X)
  rw [← a.route_order]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn,List.getElem_zip]

theorem result_eq (t : a.Tape) :
    a.result t = SplitPaths.collect a.M a.j a.B (List.ofFn a.X)
      (SplitPaths.paths a.l a.j a.u t) := by
  rw [← a.online_eq,PeelRAM.answer,zipped];rfl

noncomputable def law (a : Batch) :=
  (SplitPaths.routeWords a.j a.u).map
    (SplitPaths.collect a.M a.j a.B (List.ofFn a.X))

theorem law_eq (a : Batch) : law a = (Poisson.uniform a.Tape).map a.result := by
  rw [law,SplitPaths.routeWords,PMF.map_comp]
  exact congrArg (fun f => PMF.map f (Poisson.uniform a.Tape)) (funext fun t => (result_eq t).symm)

structure Ret (a : Batch) (s : State) (xs : List (Vec a.n)) (z : State) : Prop where
  pc : z.pc = s.pc+1032
  live : z.halted = false
  value : PeelRAM.readback a.n z.mem = xs
  count : z.mem 212 = (xs.length:ℤ)
  debit : z.mem 204 = ((a.B-xs.length:ℕ):ℤ)
  length : xs.length ≤ a.B
  dense : Edge.TableAt z.mem (z.mem 110).toNat xs.get
  old : ∀ i, 257 ≤ i → i < a.p → z.mem i = s.mem i
  tail : ∀ i, 257 ≤ i → (z.mem 115).toNat ≤ i → z.mem i = s.mem i

def cost (a : Batch) (len pc : ℕ) := a.onlineTicks + a.onlineTime len pc

theorem stage (valid : RouteBatch.Valid a) (input : RouteBatch.Input a s.mem)
    (live : s.halted = false) (here : Guest.Placed P s.pc (RouteBatch.onlineCode s.pc)) :
    ∃ μ, Stage P s (cost a P.length s.pc) (law a) (Ret a s) μ := by
  obtain ⟨out,final,dur,step⟩ := RouteBatch.online_placed valid input live here
  refine ⟨_,(step.segment.map a.result).weaken (Nat.le_add_right ..),?_,?_⟩
  · rw [RouteBatch.onlineExits,PMF.map_comp,PMF.map_comp,law_eq];rfl
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have ret := step.peel t
    refine ⟨⟨step.exit_pc t,ret.path.returned.live,ret.value,ret.count,ret.left,a.result_le t,
      ?_,fun i hi lo => step.preserve t hi (.inl lo),?_⟩,
      (step.time_le t).trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩
    · change Edge.TableAt (final t).mem ((final t).mem 110).toNat (a.result t).get
      rw [ret.dest,Int.toNat_natCast]
      exact (PeelRAM.words_iff ..).mp ret.words
    · intro i hi lo
      change ((final t).mem 115).toNat ≤ i at lo
      rw [ret.free,Int.toNat_natCast] at lo
      exact step.preserve t hi (.inr lo)

theorem physical (valid : RouteBatch.Valid a) (input : RouteBatch.Input a s.mem)
    (live : s.halted = false) (here : Guest.Placed P s.pc (RouteBatch.onlineCode s.pc)) :
    ∃ μ, Stage P s (cost a P.length s.pc) (law a) (Ret a s) μ ∧
      μ.map (fun z => PeelRAM.readback a.n z.state.mem) = law a := by
  obtain ⟨μ,step⟩ := stage valid input live here
  refine ⟨μ,step,?_⟩
  rw [← step.law]
  exact Repeat.map_on fun y hy => (step.post y hy).1.value

#print axioms replicate
#print axioms marks
#print axioms zipped
#print axioms result_eq
#print axioms law_eq
#print axioms stage
#print axioms physical
end CVPRelease.TreeLaw
