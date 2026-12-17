import ExactCVP.ReleaseKeyRow
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseFront
import ExactCVP.ReleaseShearMatrixRAMTests

/-!
# Materializing the integer shear from a tagged bit tape

* `text` takes d, m, J, the tagged tape, square, diagonal and lift pointers
  in 210 through 216. The input registers are preserved. Register 25
  returns n. There are no preconditions on working memory or output words.
* `threeText` uses 210 through 215 and computes 216 as the end of the
  diagonal. Both versions accept the compact layout in `packed`.
* `runs` and `release` use Compose.Runs. `placed` supplies a concrete
  run with exact clock, prices, prefix frame, and bounds on changed cells.
  `Execution.counts` counts actual load and store instructions.
  `Execution.controls` counts guards, control writes and control jumps.
* `imageText` and `keyText` continue directly into the existing clients.
  For those programs only, 217 and 218 supply the vector and result pointers.
  The image client accepts any signed vector in `image_any`. The linked
  key client has a placement certificate in `key_charged`.
* The level-zero shear still contains the binary block. Only the cyclic
  power is reset at level zero. Every tape word has tag one or two.

Compile suffixes Spec, Control, Trace, Setup, Power, Scan, Store, Formula, Diagonal,
Lift, Result, Run, Bounds, Placed, Clients, Key, Polynomial, Three, Tests,
then this file.
-/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

open LinftySVP.Algorithm (space)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

/-- A compact caller with a width bound involving only n and J for data,
plus the placement contribution to time. -/
theorem packed_placed {d m J : ℕ} {t : Front.Bits (15*d*m)}
    {P : Program} {s : State} (h : Input (packed d m J 258 t) s.mem)
    (live : s.halted = false) (entry : At P s.pc (code s.pc)) :
    let a := packed d m J 258 t
    let w := 12+5*a.n
    ∃ z, Execution a P s z ∧ Words a z.mem ∧
      PrefixBounds P s (ticks a) (limit a) (magnitude a.n J w) ∧
      (∀ j ≤ ticks a, ∀ v ∈ (run P j s).support, ∀ p,
        v.mem p = s.mem p ∨ bits (v.mem p) ≤ 2*magnitude a.n J w+1) ∧
      z.time ≤ s.time + timeBudget a.n J w (addressBits (s.pc+73)) ∧
      z.peak ≤ max s.peak (space s.mem + spaceBudget a.n J w) := by
  obtain ⟨z,e⟩ := placed (packed_layout d m J 258 t (by decide)) h live entry
  exact ⟨z,e,e.result.output.words,e.polynomial (packed_bits d m J t)⟩

/-- The linked unscaled client also returns at arbitrary placement, after
the exact sum of the materializer, six moves and the full matrix product. -/
theorem image_placed {a : Request} {W : Window} {q r w : ℕ} {x : Fin a.n → ℤ}
    {P : Program} {s : State} (l : Layout a W) (h : Input a s.mem)
    (lay : MatVec.Layout W a.mat q r a.n a.n) (v : Saved a q r x s.mem)
    (fit : Edge.Fits w x) (wide : 3*max w (ShearRAM.shearBits a.J) ≤ W.width)
    (live : s.halted = false) (entry : At P s.pc (fragment ctl (lowered imageText) s.pc)) :
    ∃ z, z.pc = s.pc + 110 ∧ z.halted = false ∧
      (WordsAt z.mem r (vw (Shear.applyT a.M a.J x)) ∧ WordsAt z.mem a.mat (zm a.T)) ∧
      Span W (s.pc+110) P s z (imageTicks a) ∧
      z.time ≤ s.time + W.unit (s.pc+110) * imageTicks a ∧
      LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix.WritePrefix P s
        (imageTicks a) (imageWrites a r) ∧
      ∀ j ≤ imageTicks a, ∀ y ∈ (run P j s).support,
        SameOutside (imageWrites a r) s.mem y.mem := by
  obtain ⟨_,path,out⟩ := image_exact l h lay v fit wide
  exact path.placed (post := fun u =>
    WordsAt u r (vw (Shear.applyT a.M a.J x)) ∧ WordsAt u a.mat (zm a.T))
    out P s rfl live entry _ (by rw [image_size])

/-- Choose a proof window for every signed vector. The width is never
loaded into a register, and the same text handles all vector magnitudes. -/
theorem image_any {a : Request} {W : Window} {q r : ℕ} {s : Memory}
    (x : Fin a.n → ℤ) (l : Layout a W) (h : Input a s)
    (lay : MatVec.Layout W a.mat q r a.n a.n) (v : Saved a q r x s) :
    let w := max (keyRequest a q r x).wordBits (ShearRAM.shearBits a.J)
    let U := { W with width := max a.width (3*w) }
    Runs U imageText s (imageTicks a) (imageWrites a r) (fun u =>
      WordsAt u r (vw (Shear.applyT a.M a.J x)) ∧ WordsAt u a.mat (zm a.T)) := by
  intro w U
  have build : Layout a U :=
    ⟨l.src,l.mat,l.diag,l.lift,l.srcEnd,l.matEnd,l.diagEnd,l.liftEnd,
      l.source,l.md,l.mb,l.db,le_max_left ..⟩
  have client : MatVec.Layout U a.mat q r a.n a.n :=
    ⟨lay.matrixHigh,lay.vectorHigh,lay.outputHigh,lay.matrixEnd,lay.vectorEnd,lay.outputEnd,
      lay.matrixFree,lay.vectorFree⟩
  exact image_runs build h client v (keyRequest a q r x).input_bits (le_max_right ..)

/-- In addition to the signed arrays, the lift can be used for an actual
key computation. The source vector is preserved at every prefix. -/
theorem key_charged {a : Request} {W : Window} {q r : ℕ} {s : State} {x : Fin a.n → ℤ}
    (l : Layout a W) (h : Input a s.mem) (v : Saved a q r x s.mem)
    (lay : KeyRow.Layout (keyRequest a q r x) W) (live : s.halted = false) :
    ∃ z k, WeighAll.Charged W keyText s (keyTicks a) (keyWrites a q r x)
      (fun u => WordsAt u r (vw (RouteKey.vectorKey a.M (Shear.order a.d a.m) a.J x)) ∧
        KeyRow.Encoded (keyRequest a q r x) u)
      (fun u => Edge.RowAt u q x) z k := by
  apply WeighAll.charged key_clean live (key_runs l h lay v)
  intro u fr i
  refine (fr _ ?_).trans (v.vector.data i)
  have high := v.high
  have apart := Finset.disjoint_left.mp v.free (in_range i.isLt)
  have free := lay.src i
  rw [keyWrites,Finset.mem_union,Finset.mem_union,writes,Finset.mem_union,mem_scratch,
    argsSet,mem_rg]
  exact not_or.mpr ⟨not_or.mpr ⟨by omega,apart⟩,not_or.mpr ⟨by omega,free⟩⟩

#print axioms text
#print axioms code
#print axioms threeText
#print axioms threeCode
#print axioms imageText
#print axioms keyText
#print axioms Request.M
#print axioms Request.T
#print axioms Request.B
#print axioms ticks
#print axioms budget
#print axioms charge
#print axioms timeBudget
#print axioms spaceBudget
#print axioms threeTicks
#print axioms imageTicks
#print axioms keyTicks
#print axioms packed
#print axioms limit
#print axioms schedule
#print axioms exact_run
#print axioms runs
#print axioms release
#print axioms placed
#print axioms Execution.counts
#print axioms Execution.controls
#print axioms clock_decomposition
#print axioms rounds
#print axioms ticks_eq
#print axioms stores
#print axioms weight
#print axioms Execution.polynomial
#print axioms packed_placed
#print axioms Output.widths
#print axioms Output.flat
#print axioms Output.shear_data
#print axioms Output.key_words
#print axioms three_runs
#print axioms three_placed
#print axioms image_runs
#print axioms image_any
#print axioms image_placed
#print axioms key_runs
#print axioms key_charged
#print axioms Tests.empty
#print axioms Tests.noRows
#print axioms Tests.noCols
#print axioms Tests.rootShear
#print axioms Tests.beforeTurn
#print axioms Tests.fullTurn
#print axioms Tests.afterTurn
#print axioms Tests.secondTurn
#print axioms Tests.scaledCut
#print axioms Tests.largeLevel
#print axioms Tests.stale
#print axioms Tests.embedded
#print axioms Tests.signed
#print axioms Tests.threeDirty

end CVPRelease.ShearMatrixRAM

