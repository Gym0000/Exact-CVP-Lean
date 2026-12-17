import ExactCVP.ReleaseOrientSwitchCall

/-! # Compatibility with the released arithmetic and the fixed caller -/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At Stmt fragment fragment_length fragment_seq fragment_ifPos)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Flow (Exit)
open CVP.Parameters (hot)
open Spec (Coeff)
open OrientFork (Request Raw Caps read front finish sparse)

variable {m n k L : ℕ} {r : Request m n} {body : Slot} {cap : Caps}
    {P Z : Program} {T : ℕ → ℕ} {s z : State} {μ : PMF (Exit (Coeff n))}

/-- Specialization for comparison with the original compiled image. -/
def textSlot (t : Text) : Slot := fragment ctl (lowered t)

theorem text_sites (t : Text) (pc : ℕ) :
    densePC pc = OrientFork.densePC pc ∧
    foldPC (textSlot t) pc = OrientFork.foldPC t pc ∧
    sparsePC (textSlot t) pc = OrientFork.sparsePC t pc ∧
    exitPC (textSlot t) pc = OrientFork.exitPC t pc := by
  have eq : foldPC (textSlot t) pc = OrientFork.foldPC t pc := by
    rw [foldPC, textSlot, fragment_length]
    rfl
  exact ⟨rfl, eq, congrArg (· + 128) eq, congrArg (fun x => x+128+146) eq⟩

/-- With any lowered body the linked program is instruction-for-instruction
the released Text image, including both absolute jump operands. -/
theorem text_image (t : Text) (pc : ℕ) :
    program (textSlot t) pc = OrientFork.code t pc := by
  have addr : pc + (lowered front).size + (lowered (OrientFork.denseArm t)).size + 3 =
      sparsePC (textSlot t) pc := by
    rw [OrientFork.front_size, OrientFork.dense_size, (text_sites t pc).2.2.1]
    unfold OrientFork.sparsePC OrientFork.foldPC OrientFork.densePC
    omega
  change _ = fragment ctl (.seq (lowered front)
    (.ifPos 210 (lowered sparse) (lowered (OrientFork.denseArm t)))) pc
  rw [fragment_seq, fragment_ifPos, addr]
  have no : lowered (OrientFork.denseArm t) = Stmt.seq (lowered t) (lowered finish) := rfl
  rw [no, fragment_seq, OrientFork.front_size, OrientFork.sparse_size]
  unfold program exitPC sparsePC foldPC densePC textSlot
  simp only [fragment_length, List.append_assoc]

/-- The returned operands are the original counts. The actual integer
excess, cutoff and quota are independent of the selected destination. -/
theorem Routed.arithmetic (h : Routed r body k L P s z) :
    z.mem 27 = z.mem 124 * z.mem 125 - z.mem 211 ∧
    (z.mem 211).toNat = 2^(n-hot r.c n) ∧
    z.mem 212 = 512 * z.mem 211 ∧ (z.mem 212).toNat = Meter.limit r.c n ∧
    ((z.mem 211).toNat * 2^hot r.c n = 2^n) ∧
    (z.pc = sparsePC body s.pc ↔ z.mem 210 = 1) ∧
    (z.pc = densePC s.pc ↔ z.mem 210 = 0) ∧
    (z.pc = sparsePC body s.pc ↔ z.mem 27 ≤ 0) ∧
    (z.pc = densePC s.pc ↔ 0 < z.mem 27) := by
  obtain ⟨_, _, out⟩ := h.tested.physical
  obtain ⟨diff, quota, le, gt⟩ := out.physical
  have left := h.sites_iff.1.trans out.sparse.symm
  have right := h.sites_iff.2.trans out.dense.symm
  refine ⟨?_, ?_, quota, ?_, ?_, left, right, left.trans le, right.trans gt⟩
  · rw [diff, out.left, out.right, h.tested.raw.regs.u, h.tested.raw.regs.v]
  · rw [out.power, Int.toNat_natCast]; rfl
  · rw [out.limit, Int.toNat_natCast]
  · rw [out.power, Int.toNat_natCast]; exact OrientTest.threshold_mul ..

/-- At each actual successor PC the released monadic program reduces to
the corresponding computation, for any interpretation of the draws. -/
theorem Routed.compatible (h : Routed r body k L P s z) {M : Type → Type} [Monad M]
    (coins : ∀ l, M (Fin l → Bool)) (draw : DenseCoeff.Interpreter n M) :
    (z.pc = sparsePC body s.pc →
      Orient.program r.c r.B r.t r.w r.xs r.ys coins draw = pure r.choice) ∧
    (z.pc = densePC s.pc →
      Orient.program r.c r.B r.t r.w r.xs r.ys coins draw = (do
        let a ← DenseCoeff.runWith r.c r.B r.t r.t 0 (ActualTags.bitLift r.w)
          r.xs r.ys coins draw
        let b ← DenseCoeff.runWith r.c r.B r.t 0 r.t (ActualTags.bitLift r.w)
          r.ys r.xs coins draw
        pure (Orient.combine r.B r.t a b))) :=
  ⟨fun pc => Orient.program_sparse r.B r.t r.c r.w coins draw (h.sites_iff.1.mp pc),
   fun pc => Orient.program_dense r.B r.t r.c r.w coins draw (h.sites_iff.2.mp pc)⟩

/-- The physical readout of the full caller specializes at both branch
sites. The sparse computation is stable in product order. -/
theorem Call.compatible (c : Call r body k L cap Z T P s z μ) :
    (z.pc = sparsePC body s.pc →
      r.count ≤ (z.mem 211).toNat ∧ μ.map (fun e => read n e.state.mem) = PMF.pure r.choice) ∧
    (z.pc = densePC s.pc →
      (z.mem 211).toNat < r.count ∧
      μ.map (fun e => read n e.state.mem) = (r.orders Z T).map r.combine) := by
  have h := c.route
  rw [h.tested.decision.2.1, Int.toNat_natCast, c.read_law]
  constructor
  · intro pc
    have small := r.scaled.mpr (h.sites_iff.1.mp pc)
    exact ⟨small, Request.sparse_law small Z T⟩
  · intro pc
    have big := mt r.scaled.mp (not_le.mpr (h.sites_iff.2.mp pc))
    exact ⟨lt_of_not_ge big, Request.dense_law big Z T⟩

theorem Call.first_minimum (c : Call r body k L cap Z T P s z μ)
    (pc : z.pc = sparsePC body s.pc) (pos : 0 < r.count)
    (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    let rows := Orient.pairSums (ActualTags.bitLift r.w) r.xs r.ys
    ∃ i : ℕ, e.state.mem 33 = (i : ℤ) ∧ rows[i]? = some e.value ∧
      e.state.mem 220 = CVPBase.Distance.key r.B r.t e.value ∧
      ∀ j x, rows[j]? = some x →
        CVPBase.Distance.squared r.B r.t e.value ≤ CVPBase.Distance.squared r.B r.t x ∧
        (CVPBase.Distance.squared r.B r.t e.value = CVPBase.Distance.squared r.B r.t x →
          i ≤ j) := by
  have out := (c.stage.post e he).1
  have small := r.scaled.mpr (c.route.sites_iff.1.mp pc)
  have cases := (out.small small).2.1.cases.2
  rcases cases with empty | present
  · exact (pos.ne' empty.1).elim
  · rw [out.resident.read_eq] at present
    exact present.2

#print axioms textSlot
#print axioms text_sites
#print axioms text_image
#print axioms Routed.arithmetic
#print axioms Routed.compatible
#print axioms Call.compatible
#print axioms Call.first_minimum

end CVPRelease.OrientSwitch
