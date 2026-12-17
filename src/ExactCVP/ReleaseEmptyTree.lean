import ExactCVP.ReleaseZeroMarks
import ExactCVP.ReleaseTreeLaw
import ExactCVP.ReleaseMatrixDraw
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseEmptyTreeLink
import ExactCVP.ReleaseEmptyTreeTests

/-!
# One physical empty-child tree

The host has selected the branch with zero child length in 150.
Place `code pc` in any live host. The 1191 instructions have three
successive live exits.

* `tree_spec` stops at offset 1167. The caller supplies only `Input`.
  The three control words at 117–119 have been restored, 105 points to
  the actual matrix, and 115 is a clean cursor. The full `PeelRAM.Output`
  is available, including the debit and chronological signed outputs.
* `append_spec` stops at 1187 with the peel header and the updated
  concatenation. `Room.of_quota` is a sufficient static reservation.
* `release` includes four restart instructions and exports the next
  `Input`. It uses the actual count and first unused word. `spec` exposes
  all three stages of the same run. `consumer` composes a continuation.

The physical reservation uses 228 and 229 for the stride argument and
rank temporary. `reserve_eq` proves agreement with `ZeroMarks.reserve`.
Both 140–159 and 240–255 survive every instruction. If 257–264 are owned
by the caller, placing the concatenation at 265 or later protects them.
The only earlier high cells eligible for writing are the actual append.

`Execution.conditional` conditions on the drawn matrix. `Law` gives the
joint readback law, and `Args.series` and `Args.trial` connect it to
the empty series experiment. `Physical.charges` counts real random
opcodes, `formula` gives the polynomial charge and `counter_width`
isolates the dependence on the old count. `first` includes ForestArgs.

Build suffixes in order Code, Frame, Reserve, Prepare, Draw, Online,
Output, Append, Restart, Cost, Stage, Law, Prefix, Coins, Forest,
Consumer, Link, Tests, then this entry.
-/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {s : State} {a : Args} {xs : List (Vec a.n)}

/-- No room or positivity assumption is used to produce and peel a tree. -/
theorem tree_spec (h : Input a s.mem) (live : s.halted = false)
    (site : At P s.pc (image tree s.pc)) :
    ∃ μ, Stage P s (a.treeCharge P.length s.pc) a.law (Peeled a s) μ ∧
      Law a μ ∧
      (∀ y ∈ μ.support,
        PeelRAM.Output (a.source y.value) a.B y.state.mem ∧
        PeelRAM.readback a.n y.state.mem = SplitPaths.collect y.value.1 a.j a.B
          (ZeroMarks.zeros a.n a.u) (readPaths a y.state.mem) ∧
        y.state.mem 117 = s.mem 117 ∧ y.state.mem 118 = s.mem 118 ∧
        y.state.mem 119 = s.mem 119 ∧ Clean (y.state.mem 115).toNat y.state.mem ∧
        (∀ q, Bank q → y.state.mem q = s.mem q) ∧
        ∀ q, 256 < q → q < a.p → y.state.mem q = s.mem q) ∧
      ∃ ν, Stage P s (a.treeCharge P.length s.pc) a.rootLaw (Roots a s) ν ∧
        ν.map (fun y => PeelRAM.readback a.n y.state.mem) = a.rootLaw := by
  obtain ⟨v,out,final,delay,r⟩ := execute h live site
  refine ⟨_,r.stage,r.law,?_,r.consumer⟩
  intro y hy
  have p := (r.stage.post y hy).1
  exact ⟨p.output,(r.law.possible y hy).2.2,p.old.trans h.stored.symm,
    p.base.trans h.ptr.symm,p.left.trans h.remaining.symm,p.roots.clean,
    fun q b => p.frame q (tree_bank h.high b),
    fun q high earlier => p.frame q (tree_high high (.inl earlier))⟩

/-- The collector alone leaves the bottom-level header intact. -/
theorem append_spec (h : Input a s.mem) (room : Room a xs s.mem) (live : s.halted = false)
    (site : At P s.pc (image withAppend s.pc)) :
    ∃ μ, Stage P s (a.appendCharge P.length s.pc) a.law (Collected a xs s) μ ∧
      Law a μ ∧ μ.map (fun y => AppendRoots.readback a.n y.state.mem) =
        a.rootLaw.map (xs ++ ·) ∧
      ∀ y ∈ μ.support, PeelRAM.Output (a.source y.value) a.B y.state.mem ∧
        y.state.mem 117 = s.mem 117 + y.state.mem 212 ∧
        y.state.mem 118 = s.mem 118 ∧ y.state.mem 119 = s.mem 119 - 1 ∧
        Clean (y.state.mem 115).toNat y.state.mem := by
  obtain ⟨v,out,final,copied,delay,r⟩ := append h room live site
  refine ⟨_,r.stage,r.law,append_law (fun x => (r.result x).controller) _,?_⟩
  intro y hy
  have p := (r.stage.post y hy).1
  refine ⟨p.output,?_,p.controller.ptr.trans h.ptr.symm,?_,?_⟩
  · rw [p.controller.stored,List.length_append,room.length,h.stored,p.data.count,Nat.cast_add]
  · rw [p.controller.remaining,h.remaining]
    have := room.positive
    omega
  · rw [p.data.free,Int.toNat_natCast]
    exact p.data.clean

/-- One family of witnesses certifies the three stages, the common
random prefix, and the deterministic suffixes of variable length. -/
theorem spec (h : Input a s.mem) (room : Room a xs s.mem) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) :
    ∃ v out final copied ret delay, Physical P s a xs v out final copied ret delay ∧
      run P a.fixed s = a.law.map out ∧
      PrefixIn program s.mem a.fixed a.fixedWrites ∧ WritePrefix P s a.fixed a.fixedWrites ∧
      MatrixDraw.Uses P s a.fixed (a.draw.area+a.tapeLen) ∧
      Stage P s (a.treeCharge P.length s.pc) a.law (Peeled a s) (exits a final delay) ∧
      Stage P s (a.appendCharge P.length s.pc) a.law (Collected a xs s)
        (exits a copied (copyDelay a delay)) ∧
      Stage P s (a.charge P.length s.pc) a.law (Returned a xs s)
        (exits a ret (duration a delay)) ∧
      Law a (exits a ret (duration a delay)) ∧
      ∀ x, run P (duration a delay x) (out x) = PMF.pure (ret x) ∧
        Runs (a.suffixWindow x) suffix (out x).mem (duration a delay x) (a.suffixWrites x)
          (fun m => m = (ret x).mem ∧ Input (a.advance x) m ∧ Data a x m ∧
            AppendRoots.Controller a.base (a.left-1) (xs++a.roots x) m) ∧
        PrefixIn suffix (out x).mem (duration a delay x) (a.suffixWrites x) ∧
        SameOutside (a.suffixWrites x) (out x).mem (ret x).mem ∧
        RouteKeysRAM.Paid P s (ret x) (a.fixed+duration a delay x) := by
  obtain ⟨v,out,final,copied,ret,delay,r⟩ := placed h room live site
  refine ⟨v,out,final,copied,ret,delay,r,r.run_eq,program_prefix h,r.written,
    r.coins site.first.first,r.toExecution.stage,r.toAppended.stage,r.stage,r.law,fun x => ?_⟩
  obtain ⟨lib,pre,fr⟩ := r.suffix_runs x
  exact ⟨r.tail_run x,lib,pre,fr,(r.charges site x).2.2.2⟩

/-- End-to-end return with the old signed rows followed by actual new
roots. The new free pointer is published both at 115 and at 113. -/
theorem release (h : Input a s.mem) (room : Room a xs s.mem) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) :
    let price := (a.u+a.B+1)*a.rate P.length s.pc
    ∃ μ, Stage P s price a.law (Returned a xs s) μ ∧ Segment P s price μ ∧
      Law a μ ∧ μ.map (fun y => AppendRoots.readback a.n y.state.mem) =
        a.rootLaw.map (xs ++ ·) ∧
      ∀ y ∈ μ.support,
        let z := y.state
        let x := y.value
        let ys := a.roots x
        z.pc = s.pc+1191 ∧ z.halted = false ∧
        Input (a.advance x) z.mem ∧ z.mem 113 = z.mem 115 ∧ Clean (z.mem 113).toNat z.mem ∧
        z.mem 117 = ((a.old+ys.length : ℕ) : ℤ) ∧ z.mem 118 = (a.base : ℤ) ∧
        z.mem 119 = ((a.left-1 : ℕ) : ℤ) ∧ (0 < z.mem 119 ↔ 1 < a.left) ∧
        z.mem 212 = (ys.length : ℤ) ∧ ys.length ≤ a.B ∧
        PeelRAM.readback a.n z.mem = ys ∧
        ys = SplitPaths.collect x.1 a.j a.B (ZeroMarks.zeros a.n a.u) (readPaths a z.mem) ∧
        AppendRoots.readback a.n z.mem = xs++ys ∧ WordsAt z.mem a.base (cw (xs++ys)) ∧
        (∀ q, Bank q → z.mem q = s.mem q) ∧
        (∀ q, 256 < q → q < a.p → (q < a.dst ∨ a.dst+a.words x ≤ q) → z.mem q = s.mem q) ∧
        y.ticks ≤ price ∧ z.time ≤ s.time+price ∧
        RouteKeysRAM.Paid P s z y.ticks := by
  intro price
  obtain ⟨v,out,final,copied,ret,delay,r⟩ := placed h room live site
  refine ⟨_,r.stage,r.stage.segment,r.law,r.concat,?_⟩
  intro y hy z x ys
  obtain ⟨p,tm⟩ := r.stage.post y hy
  refine ⟨p.pc,p.live,p.input,p.input.free.trans p.data.free.symm,?_,p.input.stored,
    p.controller.ptr,p.controller.remaining,?_,p.data.count,a.cap x,p.data.roots,?_,
    p.controller.read,p.controller.words,fun q b => p.frame q (writes_bank h.high room.high b),
    (p.kept h.high).2.2.1,r.stage.segment.bounded _ hy,tm,
    RouteKeysRAM.paid_of_support (r.stage.segment.physical _ hy) p.live⟩
  · unfold z
    rw [p.input.free,Int.toNat_natCast]
    exact p.input.clean
  · exact p.controller.branch.1.trans (by omega)
  · unfold z
    rw [p.data.paths]
    exact a.collect x

/-- With the standard static reservation, the incoming concatenation
is inferred from the controller and its actual words. The contents of
the old rows and the unused slots are unrestricted. -/
theorem from_registers (h : Input a s.mem) (pos : 0 < a.left) (base : 256 < a.base)
    (fit : a.base+(a.old+a.B)*a.n ≤ a.p)
    (live : s.halted = false) (site : At P s.pc (code s.pc)) :
    let xs := AppendRoots.readback a.n s.mem
    ∃ μ, Stage P s (a.charge P.length s.pc) a.law (Returned a xs s) μ ∧ Law a μ ∧
      μ.map (fun y => AppendRoots.readback a.n y.state.mem) = a.rootLaw.map (xs ++ ·) := by
  intro xs
  obtain ⟨_,_,_,_,_,_,r⟩ := placed h (room_from_input h pos base fit) live site
  exact ⟨_,r.stage,r.law,r.concat⟩

/-- A generic consumer uses the same CPU and the actual remaining fuel. -/
theorem consumer {β : Type} {b : ℕ} {post : β → State → Prop}
    (h : Input a s.mem) (room : Room a xs s.mem) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) (q : a.Label → PMF β)
    (use : ∀ x z, Returned a xs s x z → ∃ μ, Stage P z b (q x) post μ) :
    ∃ μ, Stage P s (a.charge P.length s.pc+b) (a.law.bind q) post μ := by
  obtain ⟨_,_,_,_,_,_,r⟩ := placed h room live site
  exact r.consumer q fun x => use x _

#print axioms save
#print axioms args
#print axioms install
#print axioms restart
#print axioms reserveOps
#print axioms reserve
#print axioms start
#print axioms bridge
#print axioms prepare
#print axioms tree
#print axioms withAppend
#print axioms program
#print axioms image
#print axioms code
#print axioms initialized
#print axioms suffix
#print axioms Args.charge
#print axioms polynomial
#print axioms sites
#print axioms reserve_eq
#print axioms reserve_exact
#print axioms reserve_simulation
#print axioms Prepared.saved
#print axioms Prepared.reservation
#print axioms room_from_input
#print axioms bridge_runs
#print axioms Prepared.stage
#print axioms Execution.conditional
#print axioms Execution.consumer
#print axioms Execution.coins
#print axioms Physical.stage
#print axioms Physical.suffix_runs
#print axioms Physical.during
#print axioms Physical.resources
#print axioms Physical.resume
#print axioms Physical.charges
#print axioms Physical.collection
#print axioms Physical.law
#print axioms Returned.kept
#print axioms Returned.more
#print axioms Args.reserve_next
#print axioms Args.collect
#print axioms Args.signed
#print axioms Args.trial
#print axioms formula
#print axioms counter_width
#print axioms first
#print axioms auxiliary
#print axioms tree_spec
#print axioms append_spec
#print axioms spec
#print axioms release
#print axioms consumer
#print axioms from_registers
#print axioms no_arrivals
#print axioms no_quota
#print axioms Tests.two_returns
#print axioms Tests.stride_zero
#print axioms Tests.vacant_run
#print axioms Tests.mixed_run

end CVPRelease.EmptyTree
