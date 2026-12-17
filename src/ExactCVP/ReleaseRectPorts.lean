import ExactCVP.ReleaseDualDedup
import ExactCVP.ReleaseRectSetup
import ExactCVP.ReleaseGroupBuild
import ExactCVP.ReleaseRectPortsProducer
import ExactCVP.ReleaseRectPortsBoundary

/-!
# Paid port adapter for the two projections of one group

`code pc` is a fixed returning fragment of 15 instructions. It writes
only registers 120 through 133. Register 133 is zeroed first and receives
the other-list image base last. In particular the old value in 22 is copied
to 128 before any rectangular scratch writes can destroy it.

| Destination | Source | Meaning |
| --- | --- | --- |
| 120, 121 | 174, 175 | rank, original coefficient base |
| 122, 123 | 237, 221 | midpoint IDs, difference IDs |
| 124, 125 | 176, 177 | other coefficients, shift |
| 126 | 234 | first free word |
| 127, 128, 129 | 235, 22, 178 | the three actual counts |
| 130 | 165 | ambient dimension |
| 131, 132, 133 | 236, 217, 179 | three scored tables |

* `from_group` uses the two separate source maps of a DualDedup.Group.
  `from_extracted` obtains positivity and compatibility from the actual
  extraction. `from_build` and `from_selected` recover the four caller arrays.
* `Live.resume` allows unrelated operations before the adapter. They must
  retain all fourteen source words including 22, the dense data and the
  clean tail. Positions, holes and the old destination bank are irrelevant.
* `contract` exposes an exact placed run. A is the bit length of the
  maximum of the free address, rank, three counts, dimension and pc+15.
  Operand width is bounded by A+2 and time by 15·(1+3A+(A+3)²).
* `extracted_later` permits a later host call with arbitrary changes to
  scratch including 22. It retains the real ordered IDs in the joint
  observation. `extracted_pairs` covers contiguous placement via `program`.
  Saving caller words across the search is the enclosing caller's task.
* `Boundary.signed_pairs` runs the two passes, adapter and an actual
  destructive write to 22 before the rectangular call. The deterministic
  tests check the resulting counts, headers, rows and ordered ID words.
-/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open RecoverRows (Answer)
open Twice (prepare pairsLaw)
open Spec (Basis)

open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}
variable {x : Sources} {F G r j : ℕ} {A : IntTable q n} {Y : IntTable v n}
  {ids : Pairs r q} {ps raw : List (Pair n)} {ys : List (Coeff n)}
  {d : Coeff n} {all : Pairs raw.length q} {B : GroupSlice.Bases}
variable {plan : Schedule} {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ} {w : State}
  {M : Basis m n} {target left right : Fin m → ℚ}
  {ν : PMF (Exit (Answer a b v n))}

/-- A direct readback contract independent of the chosen array layout. -/
structure Wired (s u : Memory) : Prop where
  rank : u 120 = s 174
  coeff : u 121 = s 175
  mid : u 122 = s 237
  diff : u 123 = s 221
  other : u 124 = s 176
  shift : u 125 = s 177
  free : u 126 = s 234
  lenX : u 127 = s 235
  lenY : u 128 = s 22
  lenZ : u 129 = s 178
  stride : u 130 = s 165
  x : u 131 = s 236
  y : u 132 = s 217
  z : u 133 = s 179

theorem Return.wired (e : Return H p C D R h t y) : Wired t.mem y.mem := by
  have out := e.raw.ports
  have src := e.input.args.dual
  have base := e.input.args.caller
  exact ⟨out.rank.trans base.rank.symm, out.coeff.trans base.coeff.symm,
    out.mid.trans src.mid.symm, out.diff.trans src.diff.symm, out.other.trans base.other.symm,
    out.shift.trans base.shift.symm, out.free.trans src.free.symm, out.lenX.trans src.lenX.symm,
    out.lenY.trans src.lenY.symm, out.lenZ.trans base.count.symm, out.stride.trans base.dim.symm,
    out.x.trans src.x.symm, out.y.trans src.y.symm, out.z.trans base.scored.symm⟩

/-- Setup alone, including the exact stop, charged move, physical width,
and frame at every reachable prefix. The caller bank is never borrowed. -/
theorem contract (e : Live p C D R h t.mem) (running : t.halted = false)
    (well : WellFormed t) (here : Guest.Placed H t.pc (code t.pc)) :
    let A := addrWidth p n a b v m t.pc
    ∃ y, Return H p C D R h t y ∧ run H 15 t = PMF.pure y ∧ y.pc = t.pc+15 ∧
      y.halted = false ∧ WellFormed y ∧
      Runs (window p n a b v m) text t.mem 15 writes
        (fun u => u = y.mem ∧ Raw p C D R h u ∧ Live p C D R h u) ∧
      PrefixIn text t.mem 15 writes ∧ SameOutside writes t.mem y.mem ∧
      Wired t.mem y.mem ∧ Raw p C D R h y.mem ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds H t 15 (top p n a b v m) (A+2) ∧
      y.time ≤ t.time + (1 + 3*A + (A+3)^2) * 15 ∧
      y.peak ≤ t.peak + 2*(y.time-t.time) ∧
      ∀ i ≤ 15, ∀ w ∈ (run H i t).support, SameOutside writes t.mem w.mem ∧
        Live p C D R h w.mem ∧ w.mem 22 = t.mem 22 ∧
        (∀ j, 134 ≤ j → j < 200 → w.mem j = t.mem j) ∧
        ∀ j ≥ 265, w.mem j = t.mem j := by
  obtain ⟨y, ret⟩ := placed e running here
  have reached : y ∈ (run H ticks t).support := by rw [ret.run_eq, PMF.mem_support_pure_iff]
  exact ⟨y, ret, ret.run_eq, ret.physical.pc, ret.physical.live, ret.paid.well well,
    ret.runs, ret.path.writes, ret.path.frame, ret.wired, ret.raw, ret.width, ret.time,
    peak_le_initial_plus_twice_elapsed H _ t y well reached, ret.inputs⟩

/-- The original raw stream determines both ordered maps. At the later
call site it suffices to keep the new ports and the eight actual arrays.
The gap may have changed the PC, register 22 and the old position streams. -/
theorem extracted_later (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (o : DualDedup.Extracted W B F j raw d (prepare M target left right) A h all s t.mem)
    (hy : 0 < ys.length) (old : Resident x G (prepare M target left right) A ys.get h s)
    (le : G ≤ F) (sep : Between G F B (GroupSlice.positions raw d).length m)
    (tail : Guest.Clean (finish F (GroupSlice.positions raw d).length m) s)
    (running : t.halted = false) (here : Guest.Placed H t.pc (code t.pc)) :
    let C := prepare M target left right
    let ps := selectPairs raw d
    let loc := bank x F (GroupSlice.positions raw d).length m
    let R := RectSetup.rectangle C h ps ys o.positive hy
    let D := o.result.arrays
    let a := (keepRows (C.midRow h) ps).length
    let b := (keepRows C.diffRow ps).length
    R.Compatible ∧ ∃ y, Return H loc C D R h t y ∧ Wired t.mem y.mem ∧ Raw loc C D R h y.mem ∧
      ∀ {P : Program} {w : State}, w.halted = false → WellFormed w →
        Guest.Placed P w.pc (RectSetup.program w.pc Z) →
        (∀ i, 120 ≤ i → i < 134 → w.mem i = y.mem i) →
        (∀ i ∈ words loc n a b ys.length m q, w.mem i = y.mem i) →
        Guest.Clean loc.free w.mem →
        Raw loc C D R h w.mem ∧ ∃ ν, Joint P Z T plan K loc C D R h w ν ∧
          ν.map (fun e => some (RecoverRows.read loc.decoder n e.state.mem)) =
            pairsLaw M h target left right (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  obtain ⟨ok, e⟩ := from_extracted o hy old le sep tail
  obtain ⟨y, ret⟩ := placed e running here
  refine ⟨ok, y, ret, ret.wired, ret.raw, ?_⟩
  intro P w live well site
  exact later_pairs fit calls rate M target left right h _ ys o.positive hy live well site ret

#print axioms countOps
#print axioms baseOps
#print axioms text
#print axioms code
#print axioms ticks
#print axioms top
#print axioms window
#print axioms fee
#print axioms budget
#print axioms bank
#print axioms program
#print axioms Boundary.host
#print axioms Boundary.sample

#print axioms clean
#print axioms size
#print axioms length
#print axioms mem_writes
#print axioms addrWidth_eq
#print axioms width_eq
#print axioms fee_eq
#print axioms Caller.keep
#print axioms Args.keep
#print axioms Live.raw
#print axioms Below.high
#print axioms Below.mono
#print axioms Resident.move
#print axioms payload_move
#print axioms exact_run
#print axioms runs
#print axioms placed
#print axioms Return.run_eq
#print axioms Return.runs
#print axioms Return.time
#print axioms Return.arrays
#print axioms Return.wired
#print axioms Return.inputs
#print axioms contract
#print axioms from_build
#print axioms from_selected
#print axioms from_group
#print axioms after_dual
#print axioms Live.resume
#print axioms from_extracted
#print axioms extracted_placed
#print axioms Return.later
#print axioms Return.scratch
#print axioms observed
#print axioms later_pairs
#print axioms execute_pairs
#print axioms extracted_pairs
#print axioms extracted_later
#print axioms Boundary.positive
#print axioms Boundary.move_words
#print axioms Boundary.equal_counts
#print axioms Boundary.unequal_counts
#print axioms Boundary.signed_pairs

end CVPRelease.RectPorts
