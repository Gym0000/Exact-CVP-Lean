import ExactCVP.ReleaseCanonRowsLinked

/-! # The completed greedy replay, with no new machine arguments -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm (space run_add run_one)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {x q y' : State} {i : ℕ}

open BasisGrid (fieldBase gridBase frontier)
variable {U : Tiny.Change n} {mid : State}

/-- The old scale stays in the flag and in the current projection
descriptor. Register 220 separately reports the product over reduced fields. -/
theorem Linked.scales (h : Linked P x mid y' k c a X y D A B t U w) :
    y'.mem 235 = D ∧ y'.mem 243 = D ∧ y'.mem 220 = (Twice.inputDen A t : ℤ) ∧
    y'.mem 220 = (CVPBase.Distance.denominator A t : ℤ) ∧ 0 < y'.mem 220 :=
  ⟨h.resident.input.args.denom, h.resident.header.den, h.rows.result.prepared.common,
    h.rows.result.prepared.exactDen, h.rows.result.prepared.positive⟩

theorem Linked.prefix_frame (h : Linked P x mid y' k c a X y D A B t U w)
    (hi : i ≤ k+ticks m n) (hq : q ∈ (run P i x).support) :
    (∀ j, 257 ≤ j → j < a.free → q.mem j = x.mem j) ∧
    (∀ j, 240 ≤ j → j ≤ 255 → j ≠ 247 → j ≠ 248 → q.mem j = x.mem j) := by
  by_cases small : i ≤ k
  · have fr := (h.grid.prefix_at small hq).2.1
    exact ⟨fr.high, fun j lo top ne ne' => fr.keep j (.inl ⟨lo,top,ne,ne'⟩)⟩
  have rep : i = k+(i-k) := (Nat.add_sub_of_le (by omega)).symm
  rw [rep, h.grid.resume] at hq
  have fr := (h.rows.prefix_at (by omega) hq).2.1
  have kept := h.grid.result.preserved.trans fr.preserved
  exact ⟨kept.high,fun j lo top _ _ => kept.registers j lo top⟩

/-- All input hypotheses are those of BasisGrid.greedy. The transient
Grid state and the final two-target state are in the same execution. -/
theorem greedy (tapes : Greedy.Tapes n)
    (data : FlagLayout.Data c B t a X (Greedy.replay B tapes n).change n x.mem)
    (full : LinearIndependent ℚ B.col)
    (updated : X = GramRebase.multiply (GramScale.columns B t) (Greedy.replay B tapes n).change)
    (hn : 0 < n) (small : GramRAM.Small w X (GramScale.rhs B t))
    (denBits : bits (Twice.inputDen B t : ℤ) ≤ w)
    (live : x.halted = false) (here : At P x.pc (linked x.pc)) :
    let stage := Greedy.replay B tapes n
    let A := stage.basis
    let f := frontier a m n (Grid.entryBits A)
    let E := linkedWrites a m n (Grid.entryBits A)
    ∃ mid z k, Linked P x mid z k c a X (GramScale.rhs B t)
        (Twice.inputDen B t) A B t stage.change w ∧
      Runs (linkedWindow a m n w) linkedText x.mem (k+ticks m n) E
        (fun v => v = z.mem ∧ Result f w A t mid.mem v) ∧
      run P k x = PMF.pure mid ∧ mid.pc = x.pc+347 ∧ mid.halted = false ∧
      run P (ticks m n) mid = PMF.pure z ∧
      run P (k+ticks m n) x = PMF.pure z ∧ z.pc = x.pc+423 ∧ z.halted = false ∧
      PrefixIn linkedText x.mem (k+ticks m n) E ∧
      WritePrefix P x (k+ticks m n) E ∧ SameOutside E x.mem z.mem ∧
      (∀ j ≤ k+ticks m n, ∀ q ∈ (run P j x).support, BasisGrid.Payload B t a X stage.change q.mem) ∧
      BasisGrid.Payload B t a X stage.change z.mem ∧ BasisGrid.Preserved a x.mem z.mem ∧
      DenomRAM.Billed P x z (k+ticks m n) ∧ k+ticks m n ≤ linkedTicks m n w ∧
      z.time ≤ x.time + linkedTime m n w a.free.size x.pc.size ∧
      BasisGrid.readBasis z.mem m n = A ∧ BasisGrid.readGrid z.mem = GridSolve.widths A ∧
      z.mem 235 = (Twice.inputDen B t : ℤ) ∧ z.mem 220 = (Twice.inputDen A t : ℤ) ∧
      WordsAt z.mem f (Input.fields A t) ∧ Handoff A t t 0 222 223 z.mem ∧
      Handoff A t 0 t 223 222 z.mem ∧ Guest.Clean (z.mem 224).toNat z.mem ∧
      ∀ fuel, run P (k+ticks m n+fuel) x = run P fuel z := by
  intro stage A f E
  obtain ⟨first,last⟩ := linked_sites here
  obtain ⟨mid,k,grid,pay,pre,_⟩ :=
    BasisGrid.greedy tapes data full updated hn small denBits live first
  rw [← grid.pc] at last
  obtain ⟨z, rows⟩ := after_grid grid pay last
  have link : Linked P x mid z k c a X (GramScale.rhs B t) (Twice.inputDen B t)
      A B t stage.change w := ⟨here,grid,pay,rows⟩
  have old := link.resident
  have readback := old.readback link.table
  exact ⟨mid,z,k,link,link.path.runs ⟨rfl,rows.result⟩,grid.law,grid.pc,grid.live,rows.law,
    link.law,link.pc,rows.live,link.path.writes,link.path.writes P x rfl live here,link.path.frame,
    fun _ hi _ hq => link.payload_at pre hi hq,link.payload,old.preserved,link.bill,link.fuel,
    link.time,readback.2.1,readback.2.2,link.scales.1,rows.result.prepared.common,
    rows.result.fields,rows.result.left,rows.result.right,rows.result.fresh,link.resume⟩

#print axioms Linked.scales
#print axioms Linked.prefix_frame
#print axioms greedy

end CVPRelease.CanonRows
