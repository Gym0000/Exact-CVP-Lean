import ExactCVP.ReleaseTreeEdge
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTreeAppendTests

/-!
# Live nonempty tree, root collection and loop arguments

The only machine image is `image pc`. Its four sites are the entry copy,
`TreeEdge.image`, `AppendRoots.code` and the final publication block.
Register 168 receives the arrival count before the producer starts.

Use `stage` for the one-list law and both physical readbacks. Use `release`
for the joint clock, prefix, frame and execution guarantees. On a given
exit, `Path.calls`, `TreeEdge.Branch.calls` and `Copy.calls` identify the
actual library runs, their installed sites and their written regions.
`Accounting` covers the entire stopped path. A common prefix valid also
in other hosts is given by `prefixIn`.

The input includes the ordinary bank and a reservation for B additional
rows before the first scratch array. All previously accumulated values
may have arbitrary magnitudes. Only the tail beginning at J.stop must be
clean to obtain cleanliness at the returned frontier. Neither placement
nor the probability law uses cleanliness.

`reserve_of_concat` and `Ret.concat` connect the forest invariant.
`Kept.before` and `Kept.words` protect earlier storage outside the actual
writes. `Kept.sources` gives a convenient specialization when the occupied
input tables follow the reservation. `packed_input` shows satisfiability.

Compile in order with suffixes Frame, Code, Copy, Publish, Cost, Trace,
Return, Law, Prefix, Rates, Caller, Fixture, Boundary, Tests and this file.
-/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

variable {xs ys : List (Vec (15*d+r))} {left : ℕ} {x : Exit (List (Vec (15*d+r)))}
    {μ : PMF (Exit (List (Vec (15*d+r))))}

/-- Growth from the original output pointer in 219 and the exact start
of the copied suffix in terms of the entry bank. -/
theorem Ret.frontier (out : Ret J a xs left s ys z) (i : TreeEdge.Input J a s.mem)
    (res : Reserve J a xs left s.mem) :
    (s.mem 219).toNat + J.k*(15*d+r) ≤ (z.mem 113).toNat ∧
    (z.mem 113).toNat ≤ (s.mem 219).toNat + (J.k+a.B+1)*cellRate (15*d+r) a.j ∧
    (z.mem 118).toNat + (z.mem 117).toNat*(15*d+r) =
      (s.mem 166).toNat + (s.mem 165).toNat*(15*d+r) + ys.length*(15*d+r) ∧
    WordsAt z.mem ((s.mem 166).toNat + (s.mem 165).toNat*(15*d+r)) (cw ys) := by
  simp only [i.leaf.leaf.destPtr,i.bank.acc,i.bank.prior,res.count,Int.toNat_natCast]
  exact ⟨out.lower,out.cursor.2,out.cursor.1,out.fresh⟩

/-- Both clocks are bounded by a fixed power of widths per arrival or
quota slot. The sharper bound charges exactly the realized copy length. -/
theorem Execution.charge (e : Execution J a xs left P s μ) (b : J.Layout)
    (hx : x ∈ μ.support) :
    x.ticks + (x.state.time - s.time) ≤ TreeEdge.budget (inner J) a + fixed J a +
      (copyUnit J a+1)*(8*(x.value.length*(15*d+r))+13) ∧
    x.ticks + (x.state.time - s.time) ≤ (J.k+a.B+1)*(factor * width J a ^ 21) := by
  have p := e.path hx
  have cap := (p.bounds b).1
  have tm := p.time b
  have time : x.state.time - s.time ≤ price J a x.value.length := by omega
  exact ⟨(Nat.add_le_add (e.fuel_le hx) time).trans (actual cap),
    (Nat.add_le_add (e.segment.bounded x hx) (time.trans (price_mono cap))).trans
      ((linear J a).trans (Nat.mul_le_mul_left _ (polynomial J a)))⟩

/-- One complete call in an arbitrary host. Each path stops at its own
return. The schedule can resume with any sufficient amount of fuel. -/
theorem release (b : J.Valid) (g : TreeEdge.Layout J a) (input : TreeEdge.Input J a s.mem)
    (res : Reserve J a xs left s.mem) (clean : Guest.Clean J.stop s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    PrefixIn program s.mem (common J a) (arena J a xs) ∧
    ticks J a + price J a a.B ≤ (J.k+a.B+1)*rate J a ∧
    rate J a ≤ factor * width J a ^ 21 ∧
    ∃ μ, Execution J a xs left P s μ ∧
      Stage P s (budget J a) (TreeEdge.law J a) (Ret J a xs left s) μ ∧
      μ.map (fun x => (PeelRAM.readback (15*d+r) x.state.mem,
        AppendRoots.readback (15*d+r) x.state.mem)) =
        (TreeEdge.law J a).map (fun ys => (ys,xs++ys)) ∧
      (∀ N ≥ ticks J a, run P N s = μ.bind fun x => run P (N-x.ticks) x.state) ∧
      ∀ x ∈ μ.support,
        Path J a xs left P s x ∧ Accounting J a xs P s x ∧
        x.state ∈ (run P x.ticks s).support ∧
        common J a ≤ x.ticks ∧ x.ticks ≤ fuel J a x.value.length ∧
        Ret J a xs left s x.value x.state ∧
        SameOutside (writes J a xs x.value.length (x.state.mem 115).toNat) s.mem x.state.mem ∧
        (∀ i, 140 ≤ i → i < 160 → x.state.mem i = s.mem i) ∧
        WordsAt x.state.mem a.acc (cw (xs++x.value)) ∧
        Edge.TableAt x.state.mem a.acc (xs++x.value).get ∧
        x.state.mem 113 = x.state.mem 115 ∧ Guest.Clean (x.state.mem 113).toNat x.state.mem ∧
        x.ticks + (x.state.time-s.time) ≤ TreeEdge.budget (inner J) a + fixed J a +
          (copyUnit J a+1)*(8*(x.value.length*(15*d+r))+13) := by
  obtain ⟨μ,e⟩ := placed b g input res pc live code
  refine ⟨prefixIn b g input res,linear J a,polynomial J a,μ,e,e.stage b.layout g res clean pc,
    e.read_law b.layout g res clean pc,e.segment.resume,?_⟩
  intro x hx
  have p := e.path hx
  have out := p.ret b.layout g res clean pc
  exact ⟨p,p.account b.layout g res pc,e.segment.physical _ hx,p.minimum b.layout,
    e.fuel_le hx,out,out.kept.frame,fun _ lo hi => out.protect lo hi,
    out.controller.words,out.controller.table,out.next.ptr,out.clean,(e.charge b.layout hx).1⟩

/-- The ordered roots and the physical concatenation are observations of
one stage, with independent route words following the iid marks. -/
theorem stage (b : J.Valid) (g : TreeEdge.Layout J a) (input : TreeEdge.Input J a s.mem)
    (res : Reserve J a xs left s.mem) (clean : Guest.Clean J.stop s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    let target := (GDD.Prob.iidList
      ((CVP.Poisson.uniform (Front.Bits J.q.reader.count)).map (J.q.reader.read J.q.M)) J.k).bind
        fun marks => (SplitPaths.routeWords a.j J.k).map (SplitPaths.collect J.q.M a.j a.B marks)
    ∃ μ, Stage P s ((J.k+a.B+1)*rate J a) target (Ret J a xs left s) μ ∧
      μ.map (fun x => (PeelRAM.readback (15*d+r) x.state.mem,
        AppendRoots.readback (15*d+r) x.state.mem)) = target.map (fun ys => (ys,xs++ys)) := by
  intro target
  obtain ⟨μ,e⟩ := placed b g input res pc live code
  exact ⟨μ,e.stage b.layout g res clean pc,e.read_law b.layout g res clean pc⟩

#print axioms save
#print axioms publish
#print axioms program
#print axioms image
#print axioms ticks
#print axioms price
#print axioms budget
#print axioms width
#print axioms growth
#print axioms image_length
#print axioms sites
#print axioms peel_away
#print axioms edge_route
#print axioms handoff
#print axioms collect
#print axioms restore
#print axioms Path.calls
#print axioms Copy.calls
#print axioms Execution.realize
#print axioms Execution.charge
#print axioms Path.account
#print axioms Ret.loop
#print axioms Ret.frontier
#print axioms Ret.concat
#print axioms packed_input
#print axioms prefixIn
#print axioms release
#print axioms stage
#print axioms Tests.zero_count
#print axioms Tests.zero_quota
#print axioms Tests.zero_stride
#print axioms Tests.signed_append
#print axioms Tests.no_words
end CVPRelease.TreeAppend
