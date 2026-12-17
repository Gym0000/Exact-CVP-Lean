import ExactCVP.ReleaseGreedy
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseSVPBoost
import ExactCVP.ReleaseShortestRAMFallback
import ExactCVP.ReleaseShortestRAMHandoff
import ExactCVP.ReleaseShortestRAMPivot
import ExactCVP.ReleaseShortestRAMProvenance

/-!
# Physical cached choice for a Greedy step

The entry is `program pc`, the placement of one fixed `text`. Registers
210 through 214 contain m, n, the cleared matrix address p, the address q
of an m-word zero vector, and the coefficient base a. Register 126 holds
the number k of replies and 216 the score destination out. Register 215
is computed by the program. All input registers survive.

The caller supplies `PreparedRows a xs` beginning at a+n*n. That caller
pays for the SVP calls, decoding and materialization of every reply,
including n explicit zeros per rejection. See `prepared_decode` for the
incremental handoff. None of the identity or score slots is an input.

On return, 33 contains the zero-based ID in the concatenation of the
columns and the original tape, 220 its cleared squared length, 50 the
suffix length and 53 the source address. Ports 51 and 52 survive.
`Result.loaded` and `placed_with_pivot` connect this directly to Pivot.

* `release` gives the measured returning contract with the first original
  ID, an exact row readout and the frame for every prefix.
* `from_memory` and `placed` give the charged placed forms. The former
  uses the actual memory and code endpoints. `advance_placed` specializes
  it to a projected query.
* `store_order`, `read_order` and `stores_at` describe the real program.
  After the forward identity stores it calls `ScoreRAM.tableText` once,
  then loads the cache in order, skipping zeros and retaining equal ties.
-/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open SVPBoost (Tape)
open Spec (Basis)
open Chunks (Follows indirect)

variable {W : Window} {s : LinftySVP.Algorithm.Memory} {m n p q a out : ℕ} {e : ℚ}
  {X : IntTable m n} {xs : Tape n} {Q : Basis m n}
  {P : LinftySVP.Algorithm.Program} {x : LinftySVP.Algorithm.State}

theorem length (pc : ℕ) : (program pc).length = 87 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

theorem ticks_eq (m n k : ℕ) (pos : 0 < n) :
    ticks m n k = 10*(n*n) + (n+k)*(m*(10*n+17)+25) + 13 := by
  unfold ticks unitsTicks tableTicks coreTicks rowTicks dotTicks scanTicks
  have eq : (n+k-1)*12+12 = (n+k)*12 := by omega
  ring_nf at eq ⊢
  omega

/-- One returning execution, arbitrary ghost tape, and no supplied word bounds. -/
theorem release (pos : 0 < n) (clear : Cleared Q X e) (full : LinearIndependent ℚ Q.col)
    (h : Input p q a out X xs s) (buf : Buffers W p q a out m n xs.length) :
    let w := measured s p q a m n xs.length
    let F := writes a out n xs.length
    let t := ticks m n xs.length
    Runs (arena s p q a out m n xs.length) text s t F (fun y =>
      Result p q a out w Q X e pos xs y ∧ SameOutside F s y ∧
      Edge.rowView y (y 53).toNat n = SVPBoost.select Q pos Greedy.tie xs ∧
      ∃! i : Fin (n+xs.length), OriginalID Q pos xs i ∧
        y 33 = (i.val : ℤ) ∧ y 53 = ((a+i.val*n : ℕ) : ℤ)) ∧
    PrefixIn text s t F ∧ Observed text s (accessLog p q a out X pos xs) ∧
    t ≤ 48*((n+xs.length+1)*(m+1)*(n+1)) := by
  intro w F t
  obtain ⟨y,path,res⟩ := exact_result pos clear full h (buf.tighten _) le_rfl (window_fits ..)
  exact ⟨path.runs ⟨res,path.frame,res.read,res.provenance clear full⟩,path.writes,path.accesses,rate ..⟩

/-- Supply the physical row of the actual projected query to the reference
transition, for every possible ordered sequence of decoded outcomes. -/
theorem advance_placed {d : ℕ} (state : CVPBase.LLLState m d) (i : Fin d)
    {B : IntTable m (d-i.val)} {answers : Tape (d-i.val)}
    (full : LinearIndependent ℚ state.basis.col) (clear : Cleared (Projector.image state.basis i.val) B e)
    (h : Input p q a out B answers x.mem) (buf : Buffers W p q a out m (d-i.val) answers.length)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) :
    let r := d-i.val
    let k := answers.length
    let w := measured x.mem p q a m r k
    let H := endAddr p q a out m r k
    ∃ y, Returned H (x.pc+87) w m r P x y 87 (ticks m r k) (budget m r k) (writes a out r k) ∧
      Result p q a out w (Projector.image state.basis i.val) B e (SVPBoost.remaining i.isLt)
        answers y.mem ∧
      Greedy.advance state i answers =
        FlagStep.accumulate state i (Pivot.pivot (Edge.rowView y.mem (y.mem 53).toNat r)) := by
  obtain ⟨y,returned,res,_⟩ := from_memory (SVPBoost.remaining i.isLt) clear
    (Projector.image_independent _ full _) h buf live code
  exact ⟨y,returned,res,advance_eq state i res⟩

/-- Physical ticks in arbitrary host text, with addresses and values for
each identity store and each score store on the same execution. -/
theorem stores_at (pos : 0 < n) (h : Input p q a out X xs x.mem)
    (buf : Buffers W p q a out m n xs.length)
    (live : x.halted = false) (code : At P x.pc (program x.pc)) :
    (∀ i j : Fin n, ∀ y ∈ (LinftySVP.Algorithm.run P (unitTick (i.val*n+j.val)) x).support,
      indirect y.mem P[y.pc]? = some (.write (a+i.val*n+j.val) (SVPBoost.unit i j))) ∧
    (∀ i : Fin (n+xs.length), ∀ y ∈ (LinftySVP.Algorithm.run P (unitsTicks n + storeTick m n i.val) x).support,
      indirect y.mem P[y.pc]? = some (.write (out+i.val) (scores X 0 (rows xs) i))) := by
  obtain ⟨_,path,_⟩ := physical_exact pos h (buf.tighten _) le_rfl (window_fits ..)
  have obs := path.accesses P x rfl live code
  have hit {t : ℕ} {op : Chunks.Access}
      (atTick : (accessLog p q a out X pos xs)[t]? = some (some op)) :
      ∀ y ∈ (LinftySVP.Algorithm.run P t x).support, indirect y.mem P[y.pc]? = some op := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atTick
    exact fun y hy => (obs t lt y hy).trans eq
  exact ⟨fun i j => hit (access_unit _ _ _ _ _ _ _ i j), fun i => hit (access_score _ _ _ _ _ _ _ i)⟩

#print axioms setupOps
#print axioms unitOps
#print axioms unitsText
#print axioms ScoreRAM.tableText
#print axioms gate
#print axioms scanText
#print axioms publishOps
#print axioms text
#print axioms program
#print axioms withPivot
#print axioms clean
#print axioms length
#print axioms ticks_eq
#print axioms charge_eq
#print axioms measured_le
#print axioms prepared_decode
#print axioms prepared_cap
#print axioms chosen_eq
#print axioms chosen_original
#print axioms scale_independent
#print axioms fallback_id
#print axioms physical_exact
#print axioms exact_result
#print axioms store_order
#print axioms read_order
#print axioms stores_at
#print axioms contract
#print axioms release
#print axioms placed
#print axioms from_memory
#print axioms advance_placed
#print axioms Result.loaded
#print axioms placed_with_pivot
#print axioms Boundary.signed
#print axioms Boundary.empty
#print axioms Boundary.all_missed
#print axioms Boundary.missing
#print axioms Boundary.unit_tie

end CVPRelease.ShortestRAM
