import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseProjectRows
import ExactCVP.ReleaseBatchSetup
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseBasisGridGreedy
import ExactCVP.ReleaseBasisGridBoundary

/-!
# Resident physical grid for the current basis

The 347-instruction returning fragment consumes the completed flag header,
signed column array and target. It needs no new low-register arguments.
Its high writes start at the old free pointer. The header at 240 through
255 is restored, including the old allocation pointer in 246.

* The first 136 instructions enclose the zero cut and transpose in two
  paid transfers in each direction. The scale is still the original D.
* The next 102 instructions build a real identity and run the full query
  product and reduction. Register 204 now points past the canonical fields.
* The last 109 instructions install the resident grid argument, compute
  the profile and table, and copy the returned descriptors into 236–239.

The return keeps m, n, the signed row base, identity base, canonical basis
base and D in 230–235. Registers 236–239 hold the grid base, pair count,
measured entry width and first free address. The full grid header is live.

`normalized` exposes the separately linkable prefix. `runs` and `uniform`
are memory contracts. `release` exposes the physical execution and readback.
`Execution.calls` locates the paid internal returns. `greedy` specializes
to the completed flag with an arbitrary transcript of greedy answers.
-/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

open LinftySVP.Algorithm (space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {x : State}

/-- The fields-only entry, with the actual length of the query run and
the same bit-time polynomial available for the complete program. -/
theorem normalized (header : Header c L m n D a n x.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed x.mem a.cols X y) (unused : Guest.Clean a.free x.mem)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (small : GramRAM.Small w X y) (denBits : bits D ≤ w)
    (live : x.halted = false) (here : At P x.pc (GramRAM.code fieldText x.pc)) :
    ∃ z k, Fields c L a X y D A w x.mem z.mem ∧
      QueryRAM.Returned (window a m n w) P x z fieldText k (fieldTicks m n w)
        (fieldWrites a m n) ∧
      run P k x = PMF.pure z ∧ z.pc = x.pc+238 ∧ z.halted = false ∧
      DenomRAM.Billed P x z k ∧ k ≤ fieldPoly m n w ∧
      z.time ≤ x.time + timePoly m n w a.free.size x.pc.size ∧
      PrefixIn fieldText x.mem k (fieldWrites a m n) ∧
      Edge.TableAt z.mem (z.mem 232).toNat (GramRebase.matrix X) ∧
      Edge.TableAt z.mem (z.mem 233).toNat (1 : MatVec.Mat n n) ∧
      WordsAt z.mem (z.mem 234).toNat (Spec.basisFields A) ∧
      readBasis z.mem m n = A ∧ Guest.Clean (z.mem 204).toNat z.mem ∧
      ∀ fuel, run P (k+fuel) x = run P fuel z := by
  have h : Start c L a X y D A t w x.mem :=
    ⟨header, lay, data, unused, rep, full, hn, small, denBits⟩
  obtain ⟨z, k, ret, f, law, pc, alive, clean⟩ := field_placed h live here
  have cap : k ≤ ticks m n w := ret.steps.trans (Nat.le_add_right ..)
  have cost : z.time ≤ x.time + fee a m n w x.pc k := by
    rw [fee_eq]
    exact (ret.span (x.pc+347) (by rw [field_size]; omega)).time
  refine ⟨z, k, f, ret, law, pc, alive, ret.bill, ret.steps.trans (fields_bound ..),
    cost.trans (Nat.add_le_add_left (fee_poly cap) _), ret.pre, ?_, ?_, ?_,
    f.readback.2.1, clean, ret.resume⟩
  · rw [f.input.args.left, Int.toNat_natCast]
    exact f.input.left
  · rw [f.input.args.right, Int.toNat_natCast]
    exact f.input.right
  · rw [f.input.args.dest, Int.toNat_natCast]
    exact f.canonical.fields

/-- One physical return memory and one tick count work simultaneously in
every host, at every entry PC and with arbitrary incoming clocks. -/
theorem uniform (h : Start c L a X y D A t w s) :
    let E := writes a m n (Grid.entryBits A)
    ∃ u k, k ≤ ticks m n w ∧ Result c L a X y D A w s u ∧
      Runs (window a m n w) text s (ticks m n w) E
        (fun v => v = u ∧ Result c L a X y D A w s v) ∧
      PrefixIn text s k E ∧ SameOutside (E \ indexRegs) s u ∧
      ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (program x.pc) →
        ∃ z, z.mem = u ∧ Execution P x z k c L a X y D A t w ∧
          run P k x = PMF.pure z ∧ z.pc = x.pc+347 ∧ z.halted = false ∧
          z.time ≤ x.time + timePoly m n w a.free.size x.pc.size ∧
          ∀ fuel, run P (k+fuel) x = run P fuel z := by
  intro E
  obtain ⟨_, _, _, _, _, u, j, log, tr⟩ := trace h
  have res := tr.result h.layout
  have path := tr.path
  refine ⟨u, duration m n j log.length, tr.bound h.bound, res,
    ⟨u, _, path.steps, tr.bound h.bound, ⟨rfl, res⟩, path.frame, path.writes⟩,
    path.writes, final_frame path.frame res, ?_⟩
  rintro P x rfl live here
  obtain ⟨z, mem, ex⟩ := tr.placed h live here
  exact ⟨z, mem, ex, ex.law, ex.pc, ex.live, ex.polynomial, ex.resume⟩

/-- End-to-end release from the given column-major representation.
The rank bounds and every additional address are derived internally.
The table, the grid profile and both decoded matrices refer to the same
return. All prefix bounds use the actual return tick. -/
theorem release (header : Header c L m n D a n x.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed x.mem a.cols X y) (unused : Guest.Clean a.free x.mem)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (small : GramRAM.Small w X y) (denBits : bits D ≤ w)
    (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    let g := Grid.entryBits A
    let E := writes a m n g
    let T := timePoly m n w a.free.size x.pc.size
    ∃ z k, Execution P x z k c L a X y D A t w ∧
      Runs (window a m n w) text x.mem k E
        (fun u => u = z.mem ∧ Result c L a X y D A w x.mem u) ∧
      run P k x = PMF.pure z ∧ z.pc = x.pc+347 ∧ z.halted = false ∧
      PrefixIn text x.mem k E ∧ WritePrefix P x k E ∧ SameOutside E x.mem z.mem ∧
      SameOutside (E \ indexRegs) x.mem z.mem ∧
      (∀ j < k, ∀ v ∈ (run P j x).support, x.pc ≤ v.pc ∧ v.pc < x.pc+347) ∧
      (∀ j ≤ k, ∀ v ∈ (run P j x).support, PrefixFrame a m n g x.mem v.mem ∧
        GramRAM.Packed v.mem a.cols X y) ∧
      DenomRAM.Billed P x z k ∧ k ≤ tickPoly m n w ∧
      z.time ≤ x.time + fee a m n w x.pc k ∧ fee a m n w x.pc k ≤ T ∧
      z.peak ≤ max x.peak (space x.mem + spacePoly m n w a.free.size x.pc.size) ∧
      Header c L m n D a n z.mem ∧ GramRAM.Packed z.mem a.cols X y ∧
      Preserved a x.mem z.mem ∧
      (∀ U : Tiny.Change n, Edge.TableAt x.mem a.change U → Edge.TableAt z.mem a.change U) ∧
      z.mem 235 = D ∧ Edge.TableAt z.mem (z.mem 232).toNat (GramRebase.matrix X) ∧
      Edge.TableAt z.mem (z.mem 233).toNat (1 : MatVec.Mat n n) ∧
      WordsAt z.mem (z.mem 234).toNat (Spec.basisFields A) ∧
      GridRAM.Header m n g z.mem ∧ Profile a m n g z.mem ∧
      WordsAt z.mem (z.mem 236).toNat (GridRAM.pack (Grid.squares (Grid.matrixGrid A))) ∧
      (List.range (z.mem 237).toNat).map (GridRAM.pairValue z.mem (z.mem 236).toNat) =
        GridSolve.widths A ∧
      ProjectRows.readRows z.mem m n = GramRebase.matrix X ∧ readBasis z.mem m n = A ∧
      (z.mem 239).toNat = a.free + extra m n g ∧
      (z.mem 239).toNat ≤ a.free + extra m n w ∧ Guest.Clean (z.mem 239).toNat z.mem ∧
      ∀ fuel, run P (k+fuel) x = run P fuel z := by
  intro g E T
  have h : Start c L a X y D A t w x.mem :=
    ⟨header, lay, data, unused, rep, full, hn, small, denBits⟩
  obtain ⟨z, k, ex⟩ := placed h live here
  have out := ex.result
  obtain ⟨mat, units, fields, table⟩ := out.resident
  obtain ⟨signed, rational, grid, clean⟩ := out.readback
  obtain ⟨endp, cap⟩ := out.limit h.bound
  refine ⟨z, k, ex, ex.library, ex.law, ex.pc, ex.live, ex.path.writes, ex.physical.targets,
    ex.frame, ex.restored, fun _ hj _ hv => ex.inside hj hv, ?_, ex.bill,
    ex.fuel.trans (ticks_bound ..), ex.time, fee_poly ex.fuel, ex.peak_bound,
    out.header, out.packed, out.preserved, out.change lay, out.input.args.denom, mat, units,
    fields, out.grid.header, out.profile, table, grid, signed, rational, endp, cap, clean, ex.resume⟩
  intro j hj v hv
  have pre := ex.prefix_at hj hv
  exact ⟨pre.2.1, pre.2.2.1⟩

#print axioms ProjectRows.projectText
#print axioms ShortestRAM.unitsText
#print axioms BatchSetup.prepare
#print axioms QueryRAM.queryText
#print axioms GridRAM.residentText
#print axioms rowText
#print axioms normalizeText
#print axioms fieldText
#print axioms gridText
#print axioms text
#print axioms program
#print axioms row_exact
#print axioms field_runs
#print axioms normalized
#print axioms grid_runs
#print axioms runs
#print axioms uniform
#print axioms greedy
#print axioms placed
#print axioms Trace.calls
#print axioms Execution.prices
#print axioms release
#print axioms Boundary.Rectangular.relocated
#print axioms Boundary.Changed.current_grid

end CVPRelease.BasisGrid
