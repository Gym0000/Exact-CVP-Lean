import ExactCVP.ReleaseAuxEntryChart

/-! # From the physical operands to the two successive rational problems -/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

open SpineRise (ratio inputPair targetPair)
open SpineLaw (goalSq step_eq reindex)
open GramRebase (projected)
variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v : Memory}
  {s z : State} {P : Program}

theorem Record.pair (r : Record j v) : inputPair v = j.raw := by
  rw [inputPair,r.num,r.den]

theorem Record.margin_value (r : Record j v) (ok : Valid j) :
    0 < v 177 ∧ 0 < v 178 ∧ ratio (targetPair v) = goalSq j.parent := by
  obtain ⟨rep,pos⟩ := SpineRise.target_spec ok.prev.positive ok.previous n j.parent.result.index
  change 0 < (targetPair v).num ∧ 0 < (targetPair v).den ∧ _
  rw [r.margin]
  exact ⟨pos,rep.den,rep.exactValue⟩

theorem Record.terminal (r : Record j v) (ok : Valid j) :
    (v 175 = 1 ↔ j.cur.finish = n) ∧ (v 175 = 1 ↔ v 174 = v 176) := by
  have eq : v 175 = 1 ↔ j.cur.result.variance = none := by
    rw [r.stop]; cases j.cur.result.variance <;> simp
  exact ⟨eq.trans ok.ctx.terminal,by
    rw [eq,j.cur.none_iff _ ok.ctx.computed,r.cut,r.cols,Nat.cast_inj]⟩

theorem Valid.step (ok : Valid j) :
    let r := Projector.step j.basis j.cur.variance n
    r.index = j.cur.result.index ∧ r.cut.val = j.cur.cut ∧ r.variance = j.cur.result.variance := by
  have t := SpineLaw.step_cast j.rank_eq.symm (Projector.image j.A j.cur.start) j.cur.variance n
  dsimp only at t
  rw [step_eq ok.ctx] at t
  exact t

theorem Valid.nextArgs (ok : Valid j) :
    j.args = ForestArgs.nextArgs (Projector.image j.A j.parent.start)
      j.parent.variance j.cur.variance n j.afterCache := by
  have rank := ok.edge.cols.trans j.parent.remaining_eq
  have idx : (Projector.step (Projector.image (Projector.image j.A j.parent.start)
      j.parent.cut) j.cur.variance n).index = j.cur.result.index := by
    rw [SpineLaw.next_basis j.A ok.edge]
    exact (SpineLaw.step_cast _ _ _ _).1.trans (congrArg Next.Result.index (step_eq ok.ctx))
  rw [ForestArgs.nextArgs,step_eq ok.prev]
  change emitArgs n j.cur.cols j.cur.result.index j.afterCache =
    emitArgs n (j.parent.cols-j.parent.cut) _ _
  exact congrArg₂ (fun l i => emitArgs n l i j.afterCache) rank idx.symm

theorem Valid.level (ok : Valid j) :
    0 < j.cur.result.index ∧ j.cur.result.index ≤ (Regime.logarithm n)^3 ∧
    j.level = 24*Regime.logarithm n*j.cur.result.index :=
  SpineLaw.index_bounds ok.ctx ok.positive

/-- The returned scores are for all current columns, before the local
cut. The target has ambient length m. The selector will use the parent
margin and the original precision rank. -/
structure Scores (j : Job m n) (v : Memory) : Prop where
  matrix : Edge.TableAt v (v 182).toNat (projected j.X j.y j.cur.start)
  target : Edge.RowAt v (v 183).toNat j.rhs
  exactScale : v 181 = (GramCore.run j.X j.y j.cur.start).denom * j.D
  selection : TabSelect.Represents ⟨n,v 181,v 177,v 178⟩
    (projected j.X j.y j.cur.start) j.rhs (Projector.image j.A j.cur.start)
    j.point (goalSq j.parent)
  castMatrix : Edge.TableAt v (v 182).toNat (GramRebase.matrix j.cols)
  castRep : Represents j.cols j.rhs (v 181) j.basis j.point
  independent : LinearIndependent ℚ j.basis.col
  backsolve : Backsolve.Target j.current.entries j.current.target j.basis j.point

theorem scores (ok : Valid j) (data : Resident j v) (r : Record j v) : Scores j v := by
  obtain ⟨_,den,pair⟩ := r.margin_value ok
  obtain ⟨rep,full⟩ := ok.projected
  have mat : Edge.TableAt v (v 182).toNat (projected j.X j.y j.cur.start) := by
    rw [data.ports.mat,Int.toNat_natCast]; exact data.views.mat
  refine ⟨mat,?_,data.ports.den,?_,?_,?_,full,rep.read full⟩
  · rw [data.ports.vec,Int.toNat_natCast];exact data.views.vec
  · rw [data.ports.den,← pair]
    exact TabSelect.of_cut ok.rep ok.full ok.ctx.bounded n (v 177) (v 178) den
  · intro i t
    have stored := mat i (Fin.cast j.rank_eq.symm t)
    change v ((v 182).toNat+i.val*j.rank+t.val) = _
    refine (congrArg (fun l => v ((v 182).toNat+i.val*l+t.val)) j.rank_eq.symm).trans ?_
    exact stored
  · rw [data.ports.den];exact rep

/-- The dependent reader rank, the physical index and the two distinct
uses of a variance are all fixed by the same pair of frames. -/
structure Meaning (ok : Valid j) (v : Memory) : Prop where
  raw : ratio (inputPair v) = j.cur.variance
  margin : 0 < v 177 ∧ 0 < v 178 ∧ ratio (targetPair v) = goalSq j.parent
  follows : (Projector.step (Projector.image j.A j.parent.start) j.parent.variance n).variance =
    some (ratio (inputPair v))
  current : Projector.step (Projector.image j.A j.cur.start) j.cur.variance n = j.cur.result
  index : v 173 = ((Projector.step j.basis j.cur.variance n).index:ℤ)
  cut : v 174 = ((Projector.step j.basis j.cur.variance n).cut.val:ℤ)
  terminal : (v 175 = 1 ↔ j.cur.finish = n) ∧ (v 175 = 1 ↔ v 174 = v 176)
  next : j.args = ForestArgs.nextArgs (Projector.image j.A j.parent.start)
    j.parent.variance (ratio (inputPair v)) n j.afterCache
  rawColumns : v 176 = v 186
  currentRank : v 186 = v 161 - v 170
  scale : (plan ok).Q = Pick.qSq (ratio (inputPair v)) n (v 173).toNat
  depth : (plan ok).J = 24*Regime.logarithm n*(v 173).toNat
  childRank : j.rank - (Projector.step j.basis j.cur.variance n).cut.val = j.cur.remaining
  scores : Scores j v

theorem meaning (ok : Valid j) (src : Sources j v) (r : Record j v)
    (data : Resident j v) : Meaning ok v := by
  have raw : ratio (inputPair v) = j.cur.variance := r.pair ▸ ok.value
  have step := ok.step
  refine ⟨raw,r.margin_value ok,?_,step_eq ok.ctx,?_,?_,r.terminal ok,?_,
    r.cols.trans data.ports.rank.symm,?_,?_,?_,?_,scores ok data r⟩
  · rw [step_eq ok.prev,raw,ok.edge.variance]
  · rw [step.1,r.index]
  · rw [step.2.1,r.cut]
  · rw [raw,ok.nextArgs]
  · rw [data.ports.rank,src.rank,r.offset,Nat.cast_sub ok.ctx.bounded]
  · rw [r.index,Int.toNat_natCast,raw];exact plan_value ok
  · rw [r.index,Int.toNat_natCast];exact ok.level.2.2
  · rw [step.2.1,j.residual]

theorem Execution.meaning (e : Execution ok P s z k) : Meaning ok z.mem :=
  AuxEntry.meaning ok e.keep.sources e.keep.record e.data.1

#print axioms Valid.step
#print axioms Valid.nextArgs
#print axioms scores
#print axioms Execution.meaning

end CVPRelease.AuxEntry
