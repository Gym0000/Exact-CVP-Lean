import ExactCVP.ReleaseEmitCastLayout

/-!
# Observing the nonempty batch in a host program

The deterministic zero-row exit of the existing tree head falls through
to the placed LeafBatch producer. We read marks from its returned memory.
The independent path draw and peel are functional observations here.
-/

namespace CVPRelease.EmitCast

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open SpineLaw (Rows)
open Front (arrivals cap)
open CVPRelease.Flow (Exit)

variable {p l c : ℕ} {q : EndLeaf.Request 0 l p c} {a : TreeHead.Args}
    {P : Program} {s z : State}

/-- Observe a batch using only the three physical output descriptors
and the actual memory. No tape label enters this expression. -/
theorem observe_tree {μ : PMF (Exit (Rows (15*0+l)))} (j w : ℕ)
    (read : μ.map (fun x => LeafBatch.read (15*0+l) x.state.mem) =
      LeafBatch.joint q (arrivals l 0 w)) :
    (μ.bind fun x => (SplitPaths.routeWords j (arrivals l 0 w)).map
        (SplitPaths.collect q.M j (cap l 0 w) (LeafBatch.read (15*0+l) x.state.mem))) =
      SplitPaths.tree j l w q.reader.read := by
  rw [joint_tree, ← read, PMF.bind_map]
  rfl

/-- At zero shear the paid draw has one possible return. It charges
zero flips, including for positive cut and positive suffix. -/
theorem head (h : TreeHead.Entry a q s.mem) (room : a.rows+c*(2+2*(15*0+l)) ≤ a.p)
    (rows : WordsAt s.mem a.rows q.base.leaf.problem.rows) (awake : s.halted = false)
    (site : At P s.pc (TreeHead.image s.pc)) :
    let k := TreeHead.ticks a q
    let E := TreeHead.writes (a.draw 0 l)
    let price := TreeHead.polynomial a q s.pc
    ∃ z, run P k s = PMF.pure z ∧ TreeHead.outcome a q P s q.M z ∧
      z.pc = s.pc+165 ∧ z.halted = false ∧
      PrefixIn TreeHead.text s.mem k E ∧ SameOutside E s.mem z.mem ∧
      TreeHead.PaidPath P s z k 0 price E ∧ TapeRAM.PrefixSafe P s k price E ∧
      ∃ y : State, y.pc = s.pc+130 ∧
        Runs ((LeafPorts.params q (a.bases 0 l) a.k).W (LeafPorts.mass q))
          LeafPorts.text y.mem (LeafPorts.ticks (LeafPorts.mass q)) LeafPorts.writes
          (fun m => m = z.mem) := by
  intro k E price
  have ready : TreeHead.ReadyRows a q s.mem :=
    (TreeHead.readyRows_iff room h.valid.full).mpr ⟨rows, .inr (.inl rfl)⟩
  obtain ⟨_, _, _, ret, _, _, law, pre, safe, all⟩ := TreeHead.spec h ready awake site
  obtain ⟨out, tr, _⟩ := all q.M
  rw [matrix q.M, PMF.pure_map] at law
  have paid := tr.paid out.live out.time
  rw [show 15*0*l = 0 from Nat.zero_mul _] at paid
  refine ⟨ret q.M, law, out, out.pc, out.live, pre, out.frame, paid, safe, ?_⟩
  obtain ⟨y, pc, _, ports⟩ := out.prepared
  rw [keyed] at ports
  exact ⟨y, pc, ports.result (fun _ _ h => h.1)⟩

/-- Fall through from the zero-row head into the producer. Its stopping
law retains the execution trace of each batch, its true cost, and the
ordered vector array. The two images may be at any absolute PC. -/
theorem producer (out : TreeHead.outcome a q P s q.M z)
    (site : At P (s.pc+165) (LeafBatch.image (s.pc+165))) :
    let J := LeafPorts.job q (a.bases 0 l) a.k (s.pc+130)
    ∃ μ : PMF (Exit (Rows (15*0+l))),
      LeafBatch.Batch J P z μ ∧
      μ.map (fun x => LeafBatch.read (15*0+l) x.state.mem) = LeafBatch.joint q a.k ∧
      μ.map (fun x => LeafBatch.flat x.state.mem) = (LeafBatch.joint q a.k).map ForestArgs.rowWords ∧
      (∀ x ∈ μ.support, LeafBatch.Result J z x ∧
        x.state ∈ (run P x.ticks z).support ∧ x.value.length = a.k ∧
        WordsAt x.state.mem J.dst (ForestArgs.rowWords (lowerRows x.value)) ∧
        SameOutside (LeafBatch.area J 0 J.k) z.mem x.state.mem ∧
        x.state.time ≤ s.time + TreeHead.polynomial a q s.pc + J.time) ∧
      ∀ w, a.k = arrivals l 0 w →
        (μ.bind fun x => (SplitPaths.routeWords a.j (arrivals l 0 w)).map
          (SplitPaths.collect q.M a.j (cap l 0 w)
            (LeafBatch.read (15*0+l) x.state.mem))) =
          SplitPaths.tree a.j l w q.reader.read := by
  intro J
  have valid := out.valid
  have input := out.input
  rw [keyed] at valid input
  have pc : z.pc = s.pc+165 := out.pc
  have code : At P z.pc (LeafBatch.image z.pc) := by rw [pc]; exact site
  obtain ⟨μ, batch⟩ := LeafBatch.walk valid input pc out.live code
  obtain ⟨read, flat⟩ := batch.law valid.layout
  have mem : μ.map (fun x => LeafBatch.read (15*0+l) x.state.mem) = LeafBatch.joint q a.k := read
  refine ⟨μ, batch, mem, flat, ?_, fun w size => observe_tree a.j w ?_⟩
  · intro x hx
    have r := (batch.path x hx).result valid.layout
    rw [lower_words]
    exact ⟨r, batch.segment.physical x hx, r.length, r.data.words_zero, r.frame,
      r.clock.trans (Nat.add_le_add_right out.time J.time)⟩
  · rw [← size]; exact mem

#print axioms TreeHead.text
#print axioms LeafBatch.text
#print axioms observe_tree
#print axioms head
#print axioms producer

end CVPRelease.EmitCast
