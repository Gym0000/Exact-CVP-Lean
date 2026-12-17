import ExactCVP.ReleaseEmitCastHead
import ExactCVP.ReleaseEmitCastPlaced

/-!
# Using actual batch readback as the mark distribution

The host supplies the two existing images and the resident reader data.
Only the head and one batch are executed in the host. The forest product
uses independent copies of this measured law at a fixed child.
-/

namespace CVPRelease.EmitCast

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Exit)
open ForestArgs (emitArgs)
open SpineLaw (Rows depth confidence)
open Front (arrivals cap)
open RecPlan (fair)
open GDD.Prob (iidList)

variable {p l n : ℕ} (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ)
    (child : Rows (l-(Projector.step B v n).cut.val)) (pos : 0 < child.length)

/-- Read the existing child array at its original physical address.
All remaining arrays and durable registers are exactly those of TreeHead. -/
theorem entry {m : Memory} {f sums table rows qs : ℕ}
    (h : ForestArgs.Header (emitArgs n l (Projector.step B v n).index f) m)
    (full : LinearIndependent ℚ B.col) (hv : 0 < v) (hn : 0 < n) :
    let a := TreeHead.fromForest (emitArgs n l (Projector.step B v n).index f) sums table rows qs
    let q := request B y v n child pos
    TreeHead.Durable a q m → TreeHead.Fit a q →
    WordsAt m sums (LeafPorts.cumulative q) →
    WordsAt m table (ForestArgs.rowWords child) →
    WordsAt m qs q.base.leaf.problem.widths → TreeHead.Entry a q m := by
  intro a q regs fit cumulative data pairs
  have words : ForestArgs.rowWords q.xs = ForestArgs.rowWords child := child_words B v n child
  rw [← words] at data
  exact ⟨TreeHead.forest_header h _ _ _ _, regs, fit,
    request_valid B y v child pos full hv hn _ _ _ _, cumulative, data, pairs⟩

/-- At the actual return the raw pointer equals the tape base since
the raw binary array is empty. The destination skips the tape and one
temporary vector. Register 150 still counts child rows. -/
theorem ports {P : Program} {s z : State} (f sums table rows qs : ℕ) :
    let x := emitArgs n l (Projector.step B v n).index f
    let a := TreeHead.fromForest x sums table rows qs
    let q := request B y v n child pos
    let b := x.frontier + l*l + l
    let L := (mark B y v n child).bits
    TreeHead.outcome a q P s q.M z →
      z.mem 100 = (arrivals l 0 (Regime.pad n) : ℤ) ∧ z.mem 150 = (child.length : ℤ) ∧
      z.mem 153 = l ∧ z.mem 156 = ((Projector.step B v n).cut.val : ℤ) ∧
      z.mem 163 = b ∧ z.mem 200 = b ∧ z.mem 201 = L ∧
      z.mem 218 = x.frontier ∧ z.mem 219 = ((b+L+l : ℕ) : ℤ) := by
  intro x a q b L out
  have off := offsets (n := n) (i := (Projector.step B v n).index) (f := f) (l := l)
    sums table rows qs
  have raw : (a.draw 0 l).raw = b := off.2.2.2.2.1
  have free : (a.bases 0 l).free = b := off.2.2.2.2.2
  have len : q.reader.count = L := (count B y v n child).symm
  obtain ⟨num, mat, dst, tape, _⟩ := out.ports_read
  refine ⟨num, out.regs.children.trans (congrArg Nat.cast (child_count B v n child)),
    out.regs.rank.trans (congrArg Nat.cast (rank l)),
    out.regs.cut.trans (congrArg Nat.cast (window B v n).2.1),
    out.rawPtr.trans (congrArg Nat.cast raw), tape.base.trans (congrArg Nat.cast free),
    tape.len.trans (congrArg Nat.cast len), mat.trans (congrArg Nat.cast off.2.2.1), ?_⟩
  exact dst.trans (congrArg Nat.cast (congrArg₂ Nat.add (congrArg₂ Nat.add free len) (rank l)))

/-- Turn the memory marginal of one producer into the entire
conditional law. The empty matrix is internal to the request. -/
theorem memory_emit (μ : PMF (Exit (Rows (15*0+l))))
    (read : μ.map (fun x => LeafBatch.read (15*0+l) x.state.mem) =
      LeafBatch.joint (request B y v n child pos) (arrivals l 0 (Regime.pad n))) (target : ℚ) :
    let j := depth n (Projector.step B v n).index
    let w := Regime.pad n
    let u := arrivals l 0 w
    let R := Cover.repetitions l w (confidence n)
    let tree := μ.bind fun x =>
      (SplitPaths.routeWords j u).map (SplitPaths.collect (ProjectForest.empty l) j (cap l 0 w)
        (LeafBatch.read (15*0+l) x.state.mem))
    (iidList tree R).map (fun ts => finish B y target n ts.flatten) =
      RecPlan.emit fair B y v target n (confidence n) child := by
  intro j w u R
  rw [TableRows.maps_unique (ProjectForest.empty l) (request B y v n child pos).M]
  have e := observe_tree j w read
  dsimp only
  rw [e, request_reader]
  exact emit_physical B y v target n child (confidence n)

/-- At the public schedule there is no matrix input, no arbitrary mark
sampler and no hypothesis identifying the readback law. The two placed
fragments supply that law, including their stopping and frame guarantees. -/
theorem physical {P : Program} {s : State} (f sums table rows qs : ℕ) :
    let x := emitArgs n l (Projector.step B v n).index f
    let a := TreeHead.fromForest x sums table rows qs
    let c := (Projector.step (widen B) v n).cut.val
    let q := request B y v n child pos
    let J := LeafPorts.job q (a.bases 0 l) a.k (s.pc+130)
    let E := TreeHead.writes (a.draw 0 l)
    let k := TreeHead.ticks a q
    TreeHead.Entry a q s.mem → rows+c*(2+2*(15*0+l)) ≤ a.p →
    WordsAt s.mem rows q.base.leaf.problem.rows → s.halted = false →
    At P s.pc (TreeHead.image s.pc) → At P (s.pc+165) (LeafBatch.image (s.pc+165)) →
    ∃ z, run P k s = PMF.pure z ∧ TreeHead.outcome a q P s q.M z ∧
      PrefixIn TreeHead.text s.mem k E ∧ SameOutside E s.mem z.mem ∧
      TreeHead.PaidPath P s z k 0 (TreeHead.polynomial a q s.pc) E ∧
      ∃ μ : PMF (Exit (Rows (15*0+l))), LeafBatch.Batch J P z μ ∧
        μ.map (fun b => LeafBatch.read (15*0+l) b.state.mem) = LeafBatch.joint q a.k ∧
        (∀ b ∈ μ.support, SameOutside (LeafBatch.area J 0 J.k) z.mem b.state.mem ∧
          b.state.time ≤ s.time + TreeHead.polynomial a q s.pc + J.time ∧
          WordsAt b.state.mem J.dst (ForestArgs.rowWords (lowerRows b.value))) ∧
        ∀ target : ℚ,
          let tree := μ.bind fun b => (SplitPaths.routeWords a.j a.k).map
            (SplitPaths.collect (ProjectForest.empty l) a.j a.cap
              (LeafBatch.read (15*0+l) b.state.mem))
          (iidList tree a.remaining).map (fun ts => finish B y target n ts.flatten) =
            RecPlan.emit fair B y v target n (6+Regime.logarithm n) child := by
  intro x a c q J E k h room data awake site next
  obtain ⟨z, law, out, _, _, pre, fr, paid, _, _⟩ := head h room data awake site
  obtain ⟨μ, batch, read, _, post, _⟩ := producer out next
  refine ⟨z, law, out, pre, fr, paid, μ, batch, read, ?_, memory_emit B y v child pos μ read⟩
  intro b hb
  obtain ⟨_, _, _, words, frame, time⟩ := post b hb
  exact ⟨frame, time, words⟩

#print axioms entry
#print axioms ports
#print axioms memory_emit
#print axioms physical

end CVPRelease.EmitCast
