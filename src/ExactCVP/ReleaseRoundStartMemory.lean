import ExactCVP.ReleaseRoundStartRun

/-! # The root link, scorer and both column layouts in the same memory -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open ColdCache (finish chart residual held)
open GramScale (columns rhs)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {u v : Memory} {w : ℕ}

/-- The stronger prefix frame below also covers words 258 through 264. -/
structure Frame (f : ℕ) (u v : Memory) : Prop where
  low : ∀ i, held i → ¬ (165 ≤ i ∧ i ≤ 168) → v i = u i
  high : ∀ i, 258 ≤ i → i < f → v i = u i

theorem Frame.fixed (h : Frame f u v) (i : ℕ) (reg : RoundImage.fixed i)
    (other : ¬ (165 ≤ i ∧ i ≤ 168)) (cols : i ≠ 226) (ptr : i ≠ 227) : v i = u i := by
  unfold RoundImage.fixed at reg
  exact h.low i (by unfold held; omega) other

theorem Frame.descriptors (h : Frame f u v) : v 150 = u 150 ∧ v 151 = u 151 :=
  ⟨h.low _ (by unfold held; decide) (by decide),h.low _ (by unfold held; decide) (by decide)⟩

/-- Only fields of the actual returned RAM occur in this interface.
The cache allocation starts at the old first free address. -/
structure Output (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (u v : Memory) : Prop
    extends Frame f u v, ColdCache.Chart f B t v where
  startHigh : 265 ≤ f
  before : u 212 = (f:ℤ)
  cols : v 226 = (f:ℤ)
  cachePtr : v 227 = (chart f m n:ℤ)
  cursor : v 212 = (finish f m n:ℤ)
  root : v 257 = 0
  bank : v 165 = u 241 ∧ v 166 = u 240 ∧ v 167 = u 221 ∧ v 168 = u 222
  resident : ColdCache.Input p q (finish f m n) B t v

theorem Stages.output (e : Stages P s a b z p q f B t) : Output p q f B t s.mem z.mem := by
  have keep (i : ℕ) (hi : 21 < i) (other : ¬ (165 ≤ i ∧ i ≤ 168)) (link : i ≠ 257) :
      z.mem i = a.mem i :=
    (e.copy.frame _ (by rw [touched]; simp; omega)).trans (e.root.frame _ (by simp; omega))
  have top (i : ℕ) (hi : 258 ≤ i) : z.mem i = a.mem i :=
    keep _ (by omega) (by omega) (by omega)
  have old := e.cache.result
  have src := old.resident
  have entry := e.input
  have hf := entry.high
  have hp : f ≤ residual f m n := Nat.le_add_right ..
  have ha : residual f m n ≤ chart f m n := Nat.le_add_right ..
  have high (i : ℕ) (lo : 258 ≤ i) (hi : i < f) : z.mem i = s.mem i :=
    (top i lo).trans (old.high _ (by omega) hi)
  have low (i : ℕ) (h : held i) (other : ¬ (165 ≤ i ∧ i ≤ 168)) : z.mem i = s.mem i := by
    have := h
    unfold held at this
    exact (keep _ (by omega) other (by omega)).trans (old.low _ h)
  have fresh : ColdCache.Chart f B t z.mem := by
    have cache := WarmClear.Caches.keep_cache (u := z.mem) old.toChart.cache
      (fun i hi _ => top i (by omega))
    have cut := keep 214 (by decide) (by decide) (by decide)
    exact ⟨fun j hj i => (top _ (by omega)).trans (old.packed j hj i),
      fun j hj i => (top _ (by omega)).trans (old.gram j hj i),cache,cache.den,
      cut.trans old.cut,(keep 38 (by decide) (by decide) (by decide)).trans
        (old.last.trans cut.symm)⟩
  have cursor := (keep 212 (by decide) (by decide) (by decide)).trans old.cursor
  have bank (i : ℕ) (reg : held i) : b.mem i = s.mem i := by
    have := reg
    unfold held at this
    exact (e.root.frame i (by simp; omega)).trans (old.low _ reg)
  obtain ⟨r,k,l,d⟩ := loaded e.bank
  refine ⟨⟨low,high⟩,fresh,hf,entry.cursor,
    (keep _ (by decide) (by decide) (by decide)).trans old.cols,
    (keep _ (by decide) (by decide) (by decide)).trans old.cachePtr,cursor,
    (e.copy.frame _ (by decide)).trans e.zero,
    ⟨r.trans (bank _ (by unfold held; decide)),k.trans (bank _ (by unfold held; decide)),
     l.trans (bank _ (by unfold held; decide)),d.trans (bank _ (by unfold held; decide))⟩,
    ⟨(low _ (by unfold held; decide) (by decide)).trans entry.rank,
     (low _ (by unfold held; decide) (by decide)).trans entry.rows,
     (low _ (by unfold held; decide) (by decide)).trans entry.scale,
     (low _ (by unfold held; decide) (by decide)).trans entry.matrixPtr,
     (low _ (by unfold held; decide) (by decide)).trans entry.targetPtr,cursor,
     src.matrixHigh,src.targetHigh,src.matrixEnd,src.targetEnd,?_,?_,?_⟩⟩
  · intro i j
    have := src.matrixHigh
    exact (top _ (by omega)).trans (src.matrix i j)
  · intro i
    have := src.targetHigh
    exact (top _ (by omega)).trans (src.target i)
  · intro i hi
    have := src.high
    exact (top _ (by omega)).trans (src.clean _ hi)

namespace Output
variable (h : Output p q f B t u v)
include h

theorem read :
    GramRAM.Packed v (v 226).toNat (columns B t) (rhs B t) ∧
    CacheRAM.Materialized (v 227).toNat (LevelReuse.prepare B t) v ∧
    v (CacheRAM.denominator (v 227).toNat n) = v 220 ∧
    Guest.Clean (v 212).toNat v := by
  rw [h.cols,h.cachePtr,h.cursor,Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨h.packed,h.cache,h.canonical.trans h.resident.scale.symm,h.resident.clean⟩

theorem observed :
    ColdCache.readCache v n = LevelReuse.prepare B t ∧
    ColdCache.readBasis v m n = B ∧ ColdCache.readTarget v m n = t :=
  ColdCache.observed h.read.1 h.read.2.1

theorem score (wide : (cvpBits B t).length ≤ w) :
    TurnWinner.Data (finish f m n) w p q B t v := by
  have src := h.resident
  have small := (CacheRAM.wire_small B t).widen wide
  obtain ⟨r,k,l,d⟩ := h.bank
  refine ⟨src.matrixHigh,src.targetHigh,src.matrixEnd,src.targetEnd,
    r.trans ((h.low _ (by unfold held; decide) (by decide)).symm.trans src.rows),
    k.trans ((h.low _ (by unfold held; decide) (by decide)).symm.trans src.rank),
    l.trans ((h.low _ (by unfold held; decide) (by decide)).symm.trans src.matrixPtr),
    d.trans ((h.low _ (by unfold held; decide) (by decide)).symm.trans src.targetPtr),
    src.matrix,src.target,?_,?_⟩
  · rw [ColdCache.score_columns]
    exact fun i j => small.1 j i
  · rw [ColdCache.score_rhs]
    exact small.2

end Output

#print axioms Stages.output
#print axioms Output.observed
#print axioms Output.score
end CVPRelease.RoundStart
