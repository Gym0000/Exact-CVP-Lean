import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseGramScale
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseOutStream
import RSA.RAM.Lib.Scalar.Normalize
import ExactCVP.ReleaseQueryRAMPoly

/-!
# Constructing a rectangular rational query on the physical RAM

The closed 69-instruction `queryText` returns at the next PC. Registers
230–235 hold m, n, the left base p, the right base q, destination r and
positive denominator e. The arrays are signed row-major integer words.
Only cells 20–199, 236–238, 256 and the output interval are in the write
allowance. The two read-only inputs can alias. No scratch or output word
has an initial value or width requirement.

The header occupies r and r+1. At flat offset i*n+j the program writes
the numerator at r+2+2*(i*n+j) and the denominator one cell later.
The countdown visits slots in reverse order. `body_run` uses two real
loads per term and runs the scalar gcd kernel once per pair.
`dot_accesses` checks the two effective addresses on the placed machine.
`entry_eq` connects the integer computation to `Rect.computeQuery_eq`.

* `release` gives a canonical window, actual return count, physical fields,
  instruction bill, frame and polynomial bounds for arbitrary entry PCs.
* `words_run`, `query_run` and `query_placed` accept a caller's window.
  `from_memory` uses only resident words as mathematical operands.
* `twice_run`, `identity_run` and `projection_run` specialize the contract.
  `prepared_run` and `prepared_wire_run` copy the denominator from 220.
* `wire_release` adds the pointer/count setup and the physical OutStream
  loop. Supply the wire destination in 204. The generated guest source
  has its own length header and one word per tag, including the tags for
  the two dimensions. No guest or oracle is run.
* `Boundary` checks empty dimensions, negative products, cancellation,
  reduction, adjacent regions and the wire result in a placed caller.
-/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.Machine.Primitives (coinFree)

variable {P : Program} {x y v : State} {E : Finset ℕ} {t : Text} {j b : ℕ}

/-- Reusable physical and compositional interfaces for a single placement.
All quantifiers over intermediate states use the actual return count k. -/
theorem release (hp : 256 < p) (hq : 256 < q) (hr : 256 < r)
    (left : Disjoint (rg p (m*n)) (rg r (count m n)))
    (right : Disjoint (rg q (n*n)) (rg r (count m n)))
    (inp : Input p q r e X D s) (pos : 0 < e) (rep : Represents X e A) :
    let w := inputBits e X D
    let W := window p q r m n w
    let Q := Rect.computeQuery A D
    Runs W queryText s (ticks m n w) (writes r m n)
      (fun u => Output r w Q u ∧ Input p q r e X D u) ∧
    ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (code x.pc) →
      let a := addressBits (max W.hi (x.pc+69))
      let budget := pricePoly a m n w (tickPoly m n w)
      ∃ y k, Returned W P x y queryText k (ticks m n w) (writes r m n) ∧
        run P k x = PMF.pure y ∧ y.pc = x.pc+69 ∧ y.halted = false ∧
        WordsAt y.mem r (Spec.basisFields Q) ∧ Output r w Q y.mem ∧
        k ≤ tickPoly m n w ∧ y.time ≤ x.time + budget ∧
        (WellFormed x → y.peak ≤ x.peak + 2*budget) ∧
        (∀ j ≤ k, ∀ v ∈ (run P j x).support,
          SameOutside (writes r m n) s v.mem ∧ Input p q r e X D v.mem ∧
          (∀ i, 220 ≤ i → i ≤ 229 → v.mem i = s i) ∧
          ∀ i, v.mem i = s i ∨ bits (v.mem i) ≤ budget) ∧
        ∀ fuel, run P (k+fuel) x = run P fuel y := by
  intro w W Q
  have lay : Layout W p q r m n := canonical hp hq hr left right
  have bound : Bounds w e X D := inputBounds pos X D
  refine ⟨query_run lay inp rep bound le_rfl,?_⟩
  rintro H t rfl live here a budget
  obtain ⟨z,l,ret,res,_⟩ := query_placed lay inp rep bound le_rfl live here
  have cost : charge W.hi z.pc W.width (ticks m n w) ≤ budget := by
    rw [ret.pc,size]
    exact price_poly (ticks_poly m n w)
  refine ⟨z,l,ret,ret.law,ret.pc,ret.live,res.fields,res,ret.steps.trans (ticks_poly ..),
    ret.time.trans (Nat.add_le_add_left cost _),fun wf =>
      (ret.peak wf).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cost) _),?_,ret.resume⟩
  intro j hj v hv
  have fr := ret.frame_at hj hv
  exact ⟨fr,inp.keep lay fr,lay.decoder fr,fun i =>
    (ret.temps_at hj hv i).imp_right (fun h => h.trans cost)⟩

/-- The caller can place the wire after any suitable disjoint field buffer.
Only 204 is required in addition to the ordinary query arguments. -/
theorem wire_release {d : ℕ} (hp : 256 < p) (hq : 256 < q) (hr : 257 < r) (hd : 257 < d)
    (left : Disjoint (rg p (m*n)) (rg r (count m n)))
    (right : Disjoint (rg q (n*n)) (rg r (count m n)))
    (sep : Disjoint (rg r (count m n)) (rg d (capacity m n (inputBits e X D))))
    (inp : Input p q r e X D x.mem) (pos : 0 < e) (rep : Represents X e A)
    (dest : x.mem 204 = (d : ℤ)) (live : x.halted = false) (here : At P x.pc (wireCode x.pc)) :
    let w := inputBits e X D
    let hi := max (high p q r m n) (d + capacity m n w)
    let W := DenomRAM.window hi (width m n w)
    let Q := Rect.computeQuery A D
    let len := (Spec.svpBits Q).length
    let budget := pricePoly (addressBits (max hi (x.pc+125))) m n w (wirePoly m n w)
    ∃ y k, Returned W P x y wireText k (wireTicks m n w) (wireWrites r d m n len) ∧
      Encoded r d w Q y.mem ∧ run P k x = PMF.pure y ∧ y.pc = x.pc+125 ∧
      k ≤ wirePoly m n w ∧ y.time ≤ x.time + budget ∧
      (∀ i ≤ len, y.mem (d+i) = LinftySVP.Algorithm.loadBits (Spec.svpBits Q) i) ∧
      (∀ j ≤ k, ∀ v ∈ (run P j x).support,
        (∀ i, 220 ≤ i → i ≤ 229 → v.mem i = x.mem i) ∧
        ∀ i, v.mem i = x.mem i ∨ bits (v.mem i) ≤ budget) ∧
      ∀ fuel, run P (k+fuel) x = run P fuel y := by
  intro w hi W Q len budget
  have small := canonical (w := w) hp hq (by omega : 256 < r) left right
  have le : (window p q r m n w).hi ≤ W.hi := le_max_left ..
  have lay : Layout W p q r m n := ⟨hp,hq,small.destHigh,small.leftEnd.trans le,
    small.rightEnd.trans le,small.destEnd.trans le,left,right⟩
  have enc : OutStream.Layout W false r d (count m n) (width m n w) :=
    ⟨hr,hd,lay.destEnd,le_max_right ..,sep⟩
  obtain ⟨z,l,ret,out⟩ := wire_placed lay inp rep (inputBounds pos X D) le_rfl dest enc live here
  have cost : charge W.hi z.pc W.width (wireTicks m n w) ≤ budget := by
    rw [ret.pc,wire_size]
    exact price_poly (wire_poly m n w)
  refine ⟨z,l,ret,out,ret.law,ret.pc,ret.steps.trans (wire_poly ..),
    ret.time.trans (Nat.add_le_add_left cost _),out.loaded,?_,ret.resume⟩
  intro j hj v hv
  have saved := wire_decoder lay.destHigh hd (ret.frame_at hj hv)
  exact ⟨fun i lo up => saved i (by omega) (by omega),
    fun i => (ret.temps_at hj hv i).imp_right (fun h => h.trans cost)⟩

#print axioms queryText
#print axioms code
#print axioms wireText
#print axioms wireCode
#print axioms preparedText
#print axioms preparedWire
#print axioms release
#print axioms wire_release
#print axioms query_run
#print axioms dot_accesses
#print axioms query_placed
#print axioms from_memory
#print axioms twice_run
#print axioms prepared_wire_run
#print axioms projection_run
#print axioms Boundary.signed_wire

end CVPRelease.QueryRAM
