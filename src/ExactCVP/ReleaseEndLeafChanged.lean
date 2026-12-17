import ExactCVP.ReleaseEndLeafCopyWidth

/-! # Combining the three physical transfer bounds -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run space deterministicState
  bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open PickRow (Prepared Bases)
open Chunks (Access indirect)
open GaussRAM (PriceTrace relocate)

variable {d r D k H Y p dst rev : ℕ} {c : Prepared d r D k} {a : Bases}
    {s y z u v : State} {P : Program} {W V : Window} {j L : ℕ}

theorem env_mono (hi : W.hi ≤ V.hi) (wide : W.width ≤ V.width) (pc : j ≤ L) :
    (W.env j).width ≤ (V.env L).width :=
  Nat.add_le_add_right (Nat.add_le_add wide (Nat.size_le_size (max_le_max hi pc))) _

theorem Execution.copy_words (e : Execution P s y z u v c a p dst H Y rev)
    (b : Layout c a p dst) (hq : 0 < c.Q) (hy : c.leaf.Small Y) :
    let w := window c a p dst H Y
    Changed P s c.leaf.batch.ticks (2*(w.env (s.pc+524)).width+1) := by
  intro w
  let f := c.leaf.joinedWindow a H Y
  have g : PickRow.Bounds f c.leaf.batch :=
    c.leaf.prefix_bounds (c.variance_pos hq) hy (le_max_left ..)
  have lay : PickRow.Layout f a (15*d+r) k c.xs.length (c.leaf.batch.first+c.leaf.last) :=
    PickRow.prefix_layout b.reader _
  obtain ⟨hi,wide⟩ := reader_window c a p dst H Y
  exact copy_changed e.reader.first e.reader.charged.atPC.first e.reader.loadTrace
    (fun l t hit => (reads_small lay g l t hit).trans (env_mono hi wide (Nat.zero_le _)))
    (env_mono hi wide (by omega))

theorem Execution.reverse_words (e : Execution P s y z u v c a p dst H Y rev) :
    let w := window c a p dst H Y
    Changed P y rev (2*(w.env (s.pc+524)).width+1) := by
  intro w
  have atRev : At P y.pc (fragment ctl (lowered ReverseRAM.text) y.pc) :=
    e.reader.first.pc ▸ e.reader.charged.atPC.second
  have f := e.reader.second
  have pre := ReverseRAM.local_prefix f.steps f.start atRev
  obtain ⟨q,op,tr⟩ := WeighAll.trace_of_steps ReverseRAM.text_clean f.steps f.start atRev
    e.reader.reversed
  obtain ⟨hi,wide⟩ := reader_window c a p dst H Y
  have fit := env_mono hi wide (show 383 ≤ s.pc+524 by omega)
  intro j hj t ht l
  rw [tr.path j hj] at ht
  obtain rfl := (PMF.mem_support_pure_iff ..).mp ht
  rcases ReverseRAM.prefix_words tr pre (by rw [f.pc,ReverseRAM.text_size]) j hj l with small | same
  · exact .inr (small.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fit) _))
  · exact .inl same.1

theorem Execution.image_words (e : Execution P s y z u v c a p dst H Y rev)
    (b : Layout c a p dst) :
    let w := window c a p dst H Y
    Changed P z (7 + MatVec.ticks (15*d+r) (15*d+r)) (2*(w.env (s.pc+524)).width+1) := by
  intro w
  let B := (w.env (s.pc+524)).width
  have fit := (b.image H Y).width (image_width c a p dst H Y)
  have small : MatVec.sumWidth (operandBits c H Y) (15*d+r) ≤ 2*B+1 := by
    have env : (w.env 0).width ≤ B := width_mono _ _
    change MatVec.outWidth (operandBits c H Y) (15*d+r) + 1 ≤ (w.env 0).width at fit
    unfold MatVec.sumWidth
    unfold MatVec.outWidth at fit
    omega
  have transfers : ∀ t ∈ accesses c a p dst, FitsAccess (2*B+1) t := by
    rw [accesses,List.forall_mem_append]
    exact ⟨by simp [FitsAccess],schedule_bits e.operands.matrixBits e.operands.vectorBits small⟩
  have atPost : At P z.pc (fragment ctl (lowered finish) z.pc) :=
    e.reader.charged.pc ▸ e.paid.atPC.second
  have clean : coinFree (lowered finish) = true := rfl
  have offset : z.pc + (lowered finish).size = s.pc+524 := by
    rw [e.reader.pcs.2.1]
    rfl
  apply changed_of_transfers (e.moves.seq e.image) clean atPost
    (by rw [← offset]; exact le_rfl)
  intro j hj t ht
  have index : j < (accesses c a p dst).length := by rwa [accesses_length]
  rw [e.log j index t ht]
  exact transfers _ (List.getElem_mem index)

/-- Arbitrary old contents are exempt only while unchanged. This includes
the copy load, each intermediate reverse value and every MAC operation. -/
theorem Execution.changed (e : Execution P s y z u v c a p dst H Y rev)
    (b : Layout c a p dst) (hq : 0 < c.Q) (hy : c.leaf.Small Y) :
    let w := window c a p dst H Y
    Changed P s (fuel c rev) (2*(w.env (s.pc+524)).width+1) :=
  ((e.copy_words b hq hy).seq e.reader.picked e.reverse_words).seq
    e.reader.charged.returned (e.image_words b)

#print axioms Execution.copy_words
#print axioms Execution.reverse_words
#print axioms Execution.image_words
#print axioms Execution.changed

end CVPRelease.EndLeaf
