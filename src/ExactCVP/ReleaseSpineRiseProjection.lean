import ExactCVP.ReleaseSpineRiseMeaning

/-! # The rational projection and recursive emit interface -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spec (Basis)
open NextNorm (pack)
variable {m : ℕ} {A : Basis m n} {M : Type → Type} [Monad M]

theorem Emit.input (e : Emit d b p f g i v) : ratio (inputPair v) = g.variance := by
  rw [e.current]
  exact NextNorm.fraction_value _

theorem projection (ctx : Spine.Context (gsLengthSq A) n f) :
    Projector.step (Projector.image A f.start) f.variance n = f.result := by
  have exactSq : Projector.squares A = gsLengthSq A := funext (Projector.squares_eq A)
  rw [Projector.step_image,exactSq,ctx.computed]
  rfl

theorem Emit.move (e : Emit d b p f g i v) (ctx : Spine.Context (gsLengthSq A) n f) :
    (Projector.step (Projector.image A f.start) f.variance n).variance =
      some (ratio (inputPair v)) := by rw [projection ctx,e.input,e.follows.variance]

/-- The search on the iterated rational image is the actual next call,
including the local cut, index and optional variance. -/
theorem Emit.child (e : Emit d b p f g i v) (prev : Spine.Context (gsLengthSq A) n f)
    (curr : Spine.Context (gsLengthSq A) n g) :
    let B := Projector.image A f.start
    let c := (Projector.step B f.variance n).cut.val
    let C := Projector.image B c
    let z := Projector.step C (ratio (inputPair v)) n
    g.cols = n-f.start-c ∧ g.result.index = z.index ∧ g.cut = z.cut.val ∧
      g.result.variance = z.variance := by
  have exactSq : Projector.squares A = gsLengthSq A := funext (Projector.squares_eq A)
  dsimp only
  rw [projection prev, Projector.step_image, Projector.squares_image, exactSq, e.input]
  exact ⟨e.follows.cols.trans f.remaining_eq,e.follows.step_eq curr⟩

/-- Both the current search index and current rank, as required by the
public auxiliary initializer, come from the row that was just popped. -/
theorem Emit.nextArgs (e : Emit d b p f g i v) (prev : Spine.Context (gsLengthSq A) n f)
    (curr : Spine.Context (gsLengthSq A) n g) (split cap free : ℕ) :
    arguments v split cap free = ForestArgs.nextArgs (Projector.image A f.start)
      f.variance (ratio (inputPair v)) n free := by
  obtain ⟨cols,idx,_⟩ := e.child prev curr
  rw [e.args,cols,idx]
  rfl

/-- This equation uses the argument order and dependent child list of
the released recursive program. It works for every monad and bit supply. -/
theorem Emit.grow (e : Emit d b p f g i v) (prev : Spine.Context (gsLengthSq A) n f)
    (supply : RecPlan.SupplyBits M) (y : Fin m → ℚ) (confidence steps : ℕ) :
    let B := Projector.image A f.start
    let c := (Projector.step B f.variance n).cut.val
    let C := Projector.image B c
    let t := projectOff B c y
    let u := ratio (inputPair v)
    RecPlan.grow supply n confidence (steps+1) B y f.variance =
      (RecPlan.grow supply n confidence steps C t u >>=
        RecPlan.emit supply C t u (ratio (targetPair v)) n confidence) := by
  intro B c C t u
  have move : (Projector.step B f.variance n).variance = some u := e.move prev
  have idx : (Projector.step B f.variance n).index = f.result.index := by
    unfold B; rw [projection prev]
  rw [RecPlan.grow,move,e.scale,← idx]

theorem Emit.fromHeader (e : Emit d b p f g i v) (prev : Spine.Context (gsLengthSq A) n f)
    (curr : Spine.Context (gsLengthSq A) n g) (supply : RecPlan.SupplyBits M)
    (y : Fin m → ℚ) (steps split cap free : ℕ)
    (header : ForestArgs.Live (arguments v split cap free) w) :
    let B := Projector.image A f.start
    let c := (Projector.step B f.variance n).cut.val
    let C := Projector.image B c
    let t := projectOff B c y
    let u := ratio (inputPair v)
    let confidence := 6+Regime.logarithm n
    RecPlan.grow supply n confidence (steps+1) B y f.variance =
      (RecPlan.grow supply n confidence steps C t u >>=
        ForestArgs.emitFrom supply w C t u (ratio (targetPair v)) n) := by
  intro B c C t u confidence
  rw [e.nextArgs prev curr] at header
  have idx : (Projector.step B f.variance n).index = f.result.index := by
    unfold B; rw [projection prev]
  rw [e.scale,← idx]
  exact ForestArgs.grow_step supply B y _ _ (e.move prev) header steps

theorem original_args {hz : 0 < fs.length} (r : Result d p fs 0 hz v)
    (h : Schedule (gsLengthSq A) p fs b) (split cap free : ℕ) :
    arguments v split cap free =
      ForestArgs.listArgs n split cap (Projector.step A (ratio p) n).index free := by
  rw [(r.original h).2.2.2.2.2.2.2,Projector.step,
    show Projector.squares A = gsLengthSq A from funext (Projector.squares_eq A)]

/-- Physical adjacency, with the successor words still visible at the
higher address. The relation between the two offsets is an integer sum. -/
theorem Chain.edge (h : Chain d b sq p fs k P entry z L) (hi : i+1 < k) :
    ∃ later earlier : State,
      run P (arrival fs k (i+1)+1+ticks fs (i+1)) entry = PMF.pure later ∧
      run P (arrival fs k i+1+ticks fs i) entry = PMF.pure earlier ∧
      run P (3+ticks fs i) later = PMF.pure earlier ∧
      earlier.pc = later.pc ∧ later.mem 170 = earlier.mem 170 + earlier.mem 174 ∧
      later.mem 176 = earlier.mem 176 - earlier.mem 174 ∧ earlier.mem 175 = 0 ∧
      SpineRAM.readSuccessor earlier.mem (top d i) = some (inputPair later.mem) ∧
      targetPair later.mem = target (inputPair earlier.mem) n (earlier.mem 173).toNat ∧
      ratio (targetPair later.mem) =
        Pick.qSq (ratio (inputPair earlier.mem)) n (earlier.mem 173).toNat := by
  obtain ⟨a,c,y,t,c',y',t',reach,late,reach',early,resume,pc,_⟩ := h.adjacent hi
  have earlier := early.visit.one.result
  have later := late.visit.one.result
  have e := later.emit h.schedule
  have edge := e.follows
  have ld := earlier.loaded
  have ret := late.visit.placed.exec.span.run
  have ret' := early.visit.placed.exec.span.run
  refine ⟨y,y',SpineRAM.join_run (SpineRAM.join_run reach late.enter) ret,
    SpineRAM.join_run (SpineRAM.join_run reach' early.enter) ret',
    SpineRAM.join_run resume ret',?_,?_,?_,?_,?_,?_,?_⟩
  · rw [early.visit.placed.exec.pc,late.visit.placed.exec.pc,pc]
  · rw [e.start,ld.start,ld.cut,Frame.finish,Nat.cast_add]
  · rw [e.rank,ld.cols,ld.cut,Frame.remaining_eq,Nat.cast_sub (Frame.cut_le _)]
  · rw [ld.flag,edge.variance]; rfl
  · rw [earlier.rows.successor h.schedule.trace i (by have := h.cap; omega)]
    exact e.successor
  · rw [ld.pair,ld.index,Int.toNat_natCast,e.exactPair]
  · rw [earlier.value h.schedule,ld.index,Int.toNat_natCast,e.scale]

#print axioms Emit.child
#print axioms Emit.nextArgs
#print axioms Emit.grow
#print axioms Emit.fromHeader
#print axioms Chain.edge

end CVPRelease.SpineRise
