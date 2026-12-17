import ExactCVP.ReleaseColdCachePack

/-! # Register saves and the canonical Gram call -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

variable {f m n p q i w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s u v : Memory}
variable {W : Window}

/-- Facts held while the Gram routine owns 220 and 224–228. -/
structure Saved (f : ℕ) (s u : Memory) : Prop where
  cols : u 200 = (f : ℤ)
  moves : u 202 = s 224
  height : u 203 = s 231

theorem call_exact (h : Input p q f B t s)
    (lay : CacheRAM.Layout W (residual f m n) f (chart f m n) m n)
    (wide : width B t s ≤ (W.env 0).width)
    (fr : SameOutside (packWrites f m n) s u)
    (base : u 200 = (f : ℤ)) (next : u 213 = (residual f m n : ℤ))
    (data : GramRAM.Packed u f (columns B t) (rhs B t)) :
    ∃ v, ExactRun W (block callOps) u v 10 callWrites ∧ Saved f s v ∧
      CacheRAM.Initial (residual f m n) f (chart f m n) (Twice.inputDen B t)
        (columns B t) (rhs B t) v := by
  have hf := h.high
  have keep (i : ℕ) (hi : 220 ≤ i) (lt : i < 256) : u i = s i :=
    fr _ (by rw [mem_pack]; omega)
  have rank := (keep 240 (by decide) (by decide)).trans h.rank
  have rows := (keep 241 (by decide) (by decide)).trans h.rows
  have den := (keep 220 (by decide) (by decide)).trans h.scale
  have room := lay.room
  have stop := lay.qEnd
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have wf : addressBits f ≤ (W.env 0).width := address_word (i := f) (by omega)
  have wp : bits (u 213) ≤ (W.env 0).width := by rw [next]; exact address_word stop
  have delta : (residual f m n : ℤ) - f = (((n+1)*m : ℕ) : ℤ) := by
    rw [residual, RawCache.base, Nat.cast_add, add_sub_cancel_left]
  have wd : bits (u 213 - u 200) ≤ (W.env 0).width := by
    rw [next, base, delta]
    exact address_word (by omega)
  unfold width at wide
  have wo : bits (u 224) ≤ (W.env 0).width := by rw [keep 224 (by decide) (by decide)]; omega
  have wh : bits (u 231) ≤ (W.env 0).width := by rw [keep 231 (by decide) (by decide)]; omega
  have we : bits (u 220) ≤ (W.env 0).width := by
    rw [den]; exact (CacheRAM.wire_den B t).2.trans (by omega)
  have safe : safeBlock W callOps u := by
    simp [callOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, rows, wm, wn, wp, wo, wh, we, base, wf]
    rw [base] at wd
    omega
  have wr : writesIn callWrites callOps u := by
    simp [callOps, writesIn, Named.Op.lower, writeAddress, callWrites]
  have path := ExactRun.ofBlock _ safe wr
  have packed : GramRAM.Packed (evalBlock callOps u) f (columns B t) (rhs B t) := by
    intro j hj i
    exact (path.frame _ (by simp [callWrites]; omega)).trans (data j hj i)
  refine ⟨_, path, ⟨(path.frame 200 (by decide)).trans base, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, packed⟩, ?_, ?_⟩ <;>
    simp [callOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rows, rank, den, base,
      next, keep 224 (by decide) (by decide), keep 231 (by decide) (by decide), chart,
      RawCache.base, residual]

/-- The registers and packed input consumed at the unique cache site. -/
def AtCall (f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s v : Memory) : Prop :=
  Saved f s v ∧ CacheRAM.Initial (residual f m n) f (chart f m n) (Twice.inputDen B t)
    (columns B t) (rhs B t) v

theorem prepare_exact (h : Input p q f B t s) (w : ℕ) (hw : width B t s ≤ w) :
    ∃ u, ExactRun (window f m n w) prepare s u (packTicks m n + 10) (beforeWrites f m n) ∧
      AtCall f B t s u := by
  have lay := layout h.high m n w
  have wide := hw.trans (spare f m n w)
  obtain ⟨a, path, base, next, data⟩ := pack_exact h lay
    ((show (cvpBits B t).length ≤ width B t s by unfold width; omega).trans wide)
  obtain ⟨u, last, saved, ready⟩ := call_exact h lay wide path.frame base next data
  exact ⟨u, (path.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right),
    saved, ready⟩

theorem Saved.keep (h : Saved f s u) (hf : 265 ≤ f)
    (fr : SameOutside (CacheRAM.fullWrites (residual f m n) (chart f m n) m n) u v) :
    Saved f s v := by
  have lo : f ≤ residual f m n := Nat.le_add_right ..
  have keep (j : ℕ) (low : 200 ≤ j) (high : j ≤ 203) : v j = u j :=
    fr j (by rw [chart, RawCache.mem_full]; omega)
  exact ⟨(keep _ le_rfl (by decide)).trans h.cols, (keep _ (by decide) (by decide)).trans h.moves,
    (keep _ (by decide) le_rfl).trans h.height⟩

theorem full_exact (h : Input p q f B t s) (full : LinearIndependent ℚ B.col)
    (hw : width B t s ≤ w) (atCall : AtCall f B t s u) :
    ∃ v, ExactRun (window f m n w) CacheRAM.fullText u v (CacheRAM.fullTicks m n)
        (CacheRAM.fullWrites (residual f m n) (chart f m n) m n) ∧
      Saved f s v ∧ CacheRAM.Complete (residual f m n) f (chart f m n) (Twice.inputDen B t)
        (columns B t) (rhs B t) v := by
  have sep : Disjoint (rg f ((n+1)*m)) (rg (residual f m n) ((n+1)*m)) :=
    apart_disjoint (.inl le_rfl)
  obtain ⟨pos, den⟩ := CacheRAM.wire_den B t
  have cap : (cvpBits B t).length ≤ w := by unfold width at hw; omega
  obtain ⟨v, path, out⟩ := CacheRAM.full_exact (layout h.high m n w) sep atCall.2
    (GramScale.independent B t full) ((CacheRAM.wire_small B t).widen cap) pos
    (den.trans (cap.trans (spare f m n w))) le_rfl
  exact ⟨v, path, atCall.1.keep h.high path.frame, out⟩

#print axioms call_exact
#print axioms prepare_exact
#print axioms full_exact
end CVPRelease.ColdCache
