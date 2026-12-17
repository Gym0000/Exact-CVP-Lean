import ExactCVP.ReleaseTabAllocateCode

/-! Exact runs for all direct instructions. Even when no coefficient is
stored, the stride is paid for by its bit length in the window. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LinftySVP.Algorithm.Structured (Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

structure Raw (D : Bases) (l u : ℕ) (s : Memory) : Prop where
  one : s 23 = 1
  raw : s 210 = (D.raw : ℤ)
  count : s 211 = (u : ℤ)
  stride : s 212 = (l : ℤ)
  keys : s 214 = (D.free : ℤ)
  marks : s 215 = ((D.free + u : ℕ) : ℤ)
  ids : s 216 = ((D.free + u + u : ℕ) : ℤ)
  dest : s 217 = (dense D.free u : ℤ)

structure Space (F u l : ℕ) (s : Memory) : Prop where
  product : s 213 = ((u*l : ℕ) : ℤ)
  scores : s 233 = (F : ℤ)
  ids : s 234 = ((F+u : ℕ) : ℤ)
  out : s 235 = (output F u l : ℤ)
  free : s 113 = (top F u l : ℤ)

theorem stride_width (F m l u w : ℕ) :
    addressBits l ≤ ((window F m l u w).env 0).width := by
  rw [window, TabSelect.window_width]
  change l.size ≤ _
  unfold TabSelect.wordBound
  omega

theorem raw_exact (h : Below D m l u) (a : Ports D c m l u s) (w : ℕ) :
    ∃ v, ExactRun (window D.free m l u w) (block rawOps) s v 8 rawWrites ∧ Raw D l u v := by
  let W := window D.free m l u w
  have endEq : W.hi = D.free+u+u+u+u*l+u*l := rfl
  have hi := h.high
  have src := h.rawEnd
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wr : addressBits D.raw ≤ (W.env 0).width := address_word (by omega)
  have wu : addressBits u ≤ (W.env 0).width := address_word (by omega)
  have wf : addressBits D.free ≤ (W.env 0).width := address_word (by omega)
  have wl : addressBits l ≤ (W.env 0).width := stride_width ..
  have wm : bits ((D.free : ℤ) + u) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wi : bits ((D.free : ℤ) + u + u) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W rawOps s := by
    simp [rawOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands, memoryAddresses,
      Finsupp.update_apply, a.raw, a.count, a.durable.stride, a.free, wr, wu, wf, wl, wm, wi]
    omega
  have put : writesIn rawWrites rawOps s := by
    simp [rawOps, rawWrites, writesIn, lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe put, ?_⟩
  constructor <;> simp [rawOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    a.raw, a.count, a.durable.stride, a.free, dense]

theorem space_exact (h : Below D m l u) (a : Ports D c m l u s) (r : Raw D l u s) (w : ℕ) :
    ∃ v, ExactRun (window D.free m l u w) (block spaceOps) s v 5 spaceWrites ∧
      Space D.free u l v := by
  let W := window D.free m l u w
  have endEq : W.hi = D.free+u+u+u+u*l+u*l := rfl
  have hi := h.high
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wu : addressBits u ≤ (W.env 0).width := address_word (by omega)
  have wf : addressBits D.free ≤ (W.env 0).width := address_word (by omega)
  have wl : addressBits l ≤ (W.env 0).width := stride_width ..
  have wm : bits ((D.free : ℤ)+u) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wd : addressBits (dense D.free u) ≤ (W.env 0).width := address_word (by omega)
  have wp : bits ((u : ℤ)*l) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wo : bits ((dense D.free u : ℤ) + (u : ℤ)*l) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by unfold dense; omega)
  have safe : safeBlock W spaceOps s := by
    simp [spaceOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands, memoryAddresses,
      Finsupp.update_apply, a.count, a.durable.stride, r.one, r.keys, r.marks, r.dest,
      wu, wf, wl, wm, wd, wp, wo]
    omega
  have put : writesIn spaceWrites spaceOps s := by
    simp [spaceOps, spaceWrites, writesIn, lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe put, ?_⟩
  constructor <;> simp [spaceOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
    a.count, a.durable.stride, r.one, r.keys, r.marks, r.dest, top, output]

theorem data_exact (h : Below D m l xs.length) (a : Durable D c m l s)
    (unit : s 23 = 1) (sp : Space D.free xs.length l s) (fit : TabSelect.Bounds c X y xs w) :
    ∃ v, ExactRun (window D.free m l xs.length w) (block dataOps) s v 7 dataWrites ∧
      TabSelect.Extra (buffers D xs.length l) c m v := by
  let W := window D.free m l xs.length w
  have hi : D.free ≤ W.hi := by change D.free ≤ top _ _ _; rw [top_eq]; omega
  have room := h.high
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wm : addressBits m ≤ (W.env 0).width :=
    address_word ((Nat.le_add_left ..).trans (h.targetEnd.trans hi))
  have wx : addressBits D.matrix ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans (h.matrixEnd.trans hi))
  have wy : addressBits D.target ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans (h.targetEnd.trans hi))
  have data : w ≤ (W.env 0).width := by
    rw [show W = window D.free m l xs.length w from rfl, window, TabSelect.window_width]
    unfold TabSelect.wordBound
    omega
  have rank : addressBits c.n₀ ≤ (W.env 0).width := fit.rank.trans data
  have safe : safeBlock W dataOps s := by
    simp [dataOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands, memoryAddresses,
      Finsupp.update_apply, unit, a.ambient, a.matrix, a.target, a.rank, a.scale, a.numerator,
      a.denominator, wm, wx, wy, rank, fit.scale.trans data, fit.numerator.trans data,
      fit.denominator.trans data]
    omega
  have put : writesIn dataWrites dataOps s := by
    simp [dataOps, dataWrites, writesIn, lower, Op.writeAddress]
  have path := ExactRun.ofBlock _ safe put
  refine ⟨_, path, ?_⟩
  have scores := (path.frame 233 (by decide)).trans sp.scores
  have ids := (path.frame 234 (by decide)).trans sp.ids
  have out := (path.frame 235 (by decide)).trans sp.out
  refine ⟨?_, ?_, ?_, scores, ids, out, ?_, ?_, ?_, ?_⟩ <;>
    simp [dataOps, evalBlock, lower, Op.eval, Finsupp.update_apply, unit, a.ambient, a.matrix,
      a.target, a.rank, a.scale, a.numerator, a.denominator, buffers]

#print axioms raw_exact
#print axioms space_exact
#print axioms data_exact

end CVPRelease.TabAllocate
