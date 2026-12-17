import ExactCVP.ReleaseHotFramesTrace

/-! # The cached setup at the two real slot entries -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

open Spec (Basis)
open ActualTags (queries bitLift)
open HotSetup (Ready Side Gram Small shift)
open WarmClear.Caches (leftCache rightCache)

/-- The selected cleared instance and cache, including both signed pointers
and the setup width certificate. -/
structure InstanceAt {m n : ℕ} (field cache f c b : ℕ) (A : Basis m n)
    (y : Fin m → ℚ) (u : Memory) : Prop where
  fields : u field = (f : ℤ)
  pivot : u cache = (c : ℤ)
  side : Side (u field).toNat A y u
  gram : Gram (u field).toNat (u cache).toNat A y u
  small : Small (u field).toNat m n b u

variable {m n U F G p b f c : ℕ} {A : Basis m n} {y : Fin m → ℚ} {w : TapeRAM.Tape n}
    {x s : State} {u v : Memory} {xs : Rows n}

theorem cached_input (ready : Ready true x p U b A y w s) (lo : 265 ≤ U) :
    Input m (HotSetup.finish U m n) (shift U m n) (bitLift w) s.mem := by
  have high := lo.trans (HotSetup.order U m n).1
  have room : shift U m n + n ≤ HotSetup.finish U m n := by
    rw [HotSetup.finish_eq, shift]
    omega
  have o := ready.result
  exact ⟨⟨by omega, o.ports.free, ready.kept.clean⟩, o.ports.rows, o.ports.cols,
    o.ptr.lift, high, room, o.lift⟩

/-- Recover the Gram meanings from the cells that survived. Independence
need not be proved again after the cached setup. -/
theorem gram_keep (old : Gram f c A y u)
    (fields : v (WarmClear.scaleAt f m n) = u (WarmClear.scaleAt f m n))
    (same : ∀ i, c ≤ i → i < c + CacheRAM.cells n → v i = u i) :
    Gram f c A y v := by
  have a := old.materialized
  have z := WarmClear.Caches.keep_cache a same
  refine ⟨z, z.flat, HotSetup.read_cache z, z.den.trans (a.den.symm.trans
    (old.common.trans fields.symm)), ?_⟩
  intro i
  have result := old.rational i
  simp only [z.prev, z.diag, z.den, z.target, z.entries, a.prev, a.diag, a.den,
    a.target, a.entries] at result ⊢
  exact result

theorem instance_keep {field cache : ℕ}
    (fp : v field = (f : ℤ)) (cp : v cache = (c : ℤ))
    (original : WarmClear.Cleared f A y u) (gram : Gram f c A y u)
    (small : Small f m n b u) (low : 265 ≤ f) (room : WarmClear.afterSide f m n ≤ F)
    (high : 265 ≤ c) (bound : c + CacheRAM.cells n ≤ F)
    (same : ∀ i, 265 ≤ i → i < F → v i = u i) :
    InstanceAt field cache f c b A y v := by
  have side := HotSetup.retain_instance (v := v) original
    (fun i l r => same i (low.trans l) (r.trans_le room))
  have scale := side.scale.trans original.scale.symm
  have saved := gram_keep gram scale (fun i l r => same i (high.trans l) (r.trans_le bound))
  refine ⟨fp, cp, ?_, ?_, ?_⟩
  · rw [fp, Int.toNat_natCast]; exact HotSetup.side side
  · rw [fp, cp, Int.toNat_natCast, Int.toNat_natCast]; exact saved
  · rw [fp, Int.toNat_natCast]
    obtain ⟨den, score, mat⟩ := small
    refine ⟨by rw [scale]; exact den, ?_, ?_⟩
    · intro i
      rw [(side.integers i).trans (original.integers i).symm]
      exact score i
    · rw [(HotSetup.side side).columns, (HotSetup.side side).rhs,
        ← (HotSetup.side original).columns, ← (HotSetup.side original).rhs]
      exact mat

/-- The extra high interval written by the push starts after both caches. -/
theorem LeftStart.cached (start : LeftStart m (HotSetup.finish U m n) (shift U m n)
    (bitLift w) s.mem u) (ready : Ready true x p U b A y w s) :
    InstanceAt 219 233 (WarmClear.leftBase (shift U m n) n)
      (leftCache (shift U m n) m n) b A (queries A y w).1 u := by
  have o := ready.result
  have gr := (ready.gram rfl).1
  have sm := ready.leftBits
  rw [o.ptr.left, o.ptr.first, Int.toNat_natCast, Int.toNat_natCast] at gr
  rw [o.ptr.left, Int.toNat_natCast] at sm
  have high := start.stock.low
  refine instance_keep (start.field.trans o.ptr.left) (start.cache.trans o.ptr.first)
    o.left gr sm ?_ ?_ ?_ ?_ start.stock.prior
  all_goals
    simp only [HotSetup.finish, WarmClear.Caches.finish, rightCache, leftCache,
      WarmClear.limit_eq, WarmClear.after_eq, WarmClear.leftBase]
    omega

theorem RightStart.cached (start : RightStart m (HotSetup.finish U m n) G (shift U m n)
    (bitLift w) s.mem xs u) (ready : Ready true x p U b A y w s) :
    InstanceAt 232 234 (WarmClear.rightBase (shift U m n) m n)
      (rightCache (shift U m n) m n) b A (queries A y w).2 u := by
  have o := ready.result
  have gr := (ready.gram rfl).2
  have sm := ready.rightBits
  rw [o.ptr.right, o.ptr.second, Int.toNat_natCast, Int.toNat_natCast] at gr
  rw [o.ptr.right, Int.toNat_natCast] at sm
  have high := start.stock.low
  refine instance_keep (start.field.trans o.ptr.right) (start.cache.trans o.ptr.second)
    o.right gr sm ?_ ?_ ?_ ?_ start.stock.prior
  all_goals
    simp only [HotSetup.finish, WarmClear.Caches.finish, rightCache, leftCache,
      WarmClear.limit_eq, WarmClear.after_eq, WarmClear.rightBase, WarmClear.leftBase]
    omega

/-- The physical tag used by the search is available through 158 after
each push and at the final exit. -/
theorem Stock.tag {q : ℕ} (h : Stock m F q (bitLift w) u v) :
    WarmClear.readTag v (v 158).toNat n = w ∧
      WordsAt v (v 158).toNat (List.ofFn (bitLift w)) := by
  rw [h.shift, Int.toNat_natCast]
  refine ⟨?_, Edge.rowAt_iff_words.mp h.data⟩
  funext i
  rw [WarmClear.readTag, h.data i, bitLift]
  cases w i <;> decide

#print axioms cached_input
#print axioms gram_keep
#print axioms instance_keep
#print axioms LeftStart.cached
#print axioms RightStart.cached
#print axioms Stock.tag

end CVPRelease.HotFrames
