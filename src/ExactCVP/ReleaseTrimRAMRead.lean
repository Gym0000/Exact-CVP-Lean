import ExactCVP.ReleaseTrimRAMPrepare

/-! The scan loads the next physical score and computes both sides of
the signed comparison without rounding or dividing the margin. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

theorem Ready.keep (h : Ready c f s) (l : Layout W c u w)
    (fr : SameOutside (scanWrites c u) s y) : Ready c f y := by
  have := l.idsHigh
  refine ⟨h.input.keep l (fr.mono scan_subset), ?_, ?_, ?_⟩
  · exact (fr 220 (by rw [mem_scanWrites]; omega)).trans h.low
  · exact (fr 20 (by rw [mem_scanWrites]; omega)).trans h.one
  · exact (fr 22 (by rw [mem_scanWrites]; omega)).trans h.cap

structure Cursor (c : Params) (f : Fin u → ℤ) (k : ℕ) (is : List (Fin u)) (s : Memory) : Prop where
  ready : Ready c f s
  rem : s 40 = (k : ℤ)
  count : s 41 = (is.length : ℤ)
  rhs : s 42 = c.rhs
  data : IDsAt s c.ids is

theorem Cursor.control {is : List (Fin u)} (h : Cursor c f k is s) (l : Layout W c u w) :
    Cursor c f k is (s.update ctl 1) := by
  have fr := (SameOutside.refl scanRegs s).update (by decide : ctl ∈ scanRegs) 1
  exact ⟨h.ready.keep l (fr.mono Finset.subset_union_left),
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, h.rem],
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, h.count],
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, h.rhs],
    h.data.keep l.idsHigh fr⟩

def Scanning (c : Params) (f : Fin u → ℤ) (k : ℕ) (s : Memory) :=
  Cursor c f k (seen c f (u-k)) s

theorem start_exact (l : Layout W c u w) (h : Ready c f s) (fit : Bounds c f w) :
    ∃ y, ExactRun W (block startOps) s y 4 scanRegs ∧ Scanning c f u y := by
  have hi := l.room
  have words := l.words
  have wu : addressBits u ≤ (W.env 0).width := address_word l.count
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have := fit.e
  have := fit.b
  have := bits_mul_bound c.e c.e
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.input.resident.count, h.one, h.input.e,
      h.input.b, l.one, wu, zero]
    omega
  have writes : writesIn scanRegs startOps s := by
    simp [startOps, writesIn, lower, Op.writeAddress, mem_scanRegs]
  have path := ExactRun.ofBlock _ safe writes
  refine ⟨_, path, h.keep l (path.frame.mono Finset.subset_union_left), ?_, ?_, ?_, ?_⟩
  · simp [startOps, evalBlock, lower, Op.eval, Finsupp.update_apply, h.input.resident.count, h.one]
  · simp [startOps, evalBlock, lower, Op.eval, Finsupp.update_apply, seen]
  · simp [startOps, evalBlock, lower, Op.eval, Finsupp.update_apply, h.input.e, h.input.b, Params.rhs]
  · simp [IDsAt, seen]

structure Read (c : Params) (f : Fin u → ℤ) (k : ℕ) (i : Fin u) (s : Memory) : Prop where
  cursor : Cursor c f k (seen c f i.val) s
  id : s 43 = (i.val : ℤ)
  slack : s 44 = c.rhs - (f i - minimum f)*c.q + 1
  slot : s 45 = ((c.ids + (seen c f i.val).length : ℕ) : ℤ)

theorem read_exact (l : Layout W c u w) (fit : Bounds c f w) (h : Scanning c f (k+1) s)
    (i : Fin u) (idx : i.val + (k+1) = u) :
    ∃ y, ExactRun W (block readOps) s y 9 scanRegs ∧ Read c f k i y := by
  unfold Scanning at h
  rw [show u-(k+1) = i.val by omega] at h
  have ins := h.ready.input
  have hi := l.scoreEnd
  have lo := l.scoreHigh
  have words := l.words
  have wu : addressBits u ≤ (W.env 0).width := address_word l.count
  have wp : addressBits c.scores ≤ (W.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wd : addressBits c.ids ≤ (W.env 0).width := address_word (by have := l.idsEnd; omega)
  have wc : addressBits (seen c f i.val).length ≤ (W.env 0).width :=
    address_word ((seen_le ..).trans (by omega))
  have wk : bits ((k : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have addr : bits ((c.scores : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((c.scores : ℤ)+i.val).toNat = c.scores+i.val := by omega
  have index : (u : ℤ) - (k+1 : ℤ) = (i.val : ℤ) := by omega
  have ne43 : c.scores+i.val ≠ 43 := by omega
  have ne44 : c.scores+i.val ≠ 44 := by omega
  have := fit.low
  have := fit.scores i
  have := fit.q
  have := bits_sub_bound _ _ (fit.scores i) fit.low
  have := fit.left i
  have := fit.rhs
  have := fit.slack i
  have safe : safeBlock W readOps s := by
    simp [readOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, ins.resident.count, h.rem, index,
      ins.resident.base, eff, ne43, ne44, ins.resident.data i, h.ready.low,
      ins.q, h.rhs, h.ready.one, ins.ids, h.count, wu, wp, wi, wd, wc, wk, addr, l.one]
    omega
  have writes : writesIn scanRegs readOps s := by
    simp [readOps, writesIn, lower, Op.writeAddress, mem_scanRegs]
  have path := ExactRun.ofBlock _ safe writes
  refine ⟨_, path, ⟨h.ready.keep l (path.frame.mono Finset.subset_union_left),
    ?_, ?_, ?_, h.data.keep l.idsHigh path.frame⟩, ?_, ?_, ?_⟩ <;>
    simp [readOps, evalBlock, lower, Op.eval, Finsupp.update_apply, ins.resident.count,
      h.rem, index, ins.resident.base, eff, ne43, ne44, ins.resident.data i, h.ready.low,
      ins.q, h.rhs, h.ready.one, ins.ids, h.count]

#print axioms read_exact
end CVPRelease.TrimRAM
