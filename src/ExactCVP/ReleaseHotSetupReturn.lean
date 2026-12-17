import ExactCVP.ReleaseHotSetupHead

/-! # Returning both instances, restoring the controller, and keeping the physical caches -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open WarmClear (leftBase rightBase Cleared)
open WarmClear.Caches (leftCache rightCache bothWrites mem_both)

variable {p F m n b : ℕ} {s u : Memory} {B : Basis m n} {t : Fin m → ℚ}
  {c : Bool} {w : Tape n}

/-- Both caches refer to the original columns and the two targets of the same draw. -/
structure CachePair (F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n) (s : Memory) : Prop where
  first : CacheRAM.Materialized (leftCache (shift F m n) m n) (LevelReuse.prepare B (queries B t w).1) s
  second : CacheRAM.Materialized (rightCache (shift F m n) m n) (LevelReuse.prepare B (queries B t w).2) s

structure Output (c : Bool) (p F b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (s : Memory) : Prop where
  ports : Ports p (cursor c F m n) m n s
  movement : s 224 = (CanonRows.nextFree p m n : ℤ)
  ptr : Pointers p F m n s
  next : s 213 = (cursor c F m n : ℤ)
  height : s 209 = (m : ℤ)
  warm : WarmTargets.Result (bases p F m n) b B t w s
  lift : Edge.RowAt s (shift F m n) (bitLift w)
  left : Cleared (leftBase (shift F m n) n) B (queries B t w).1 s
  right : Cleared (rightBase (shift F m n) m n) B (queries B t w).2 s
  cached : c = true → CachePair F B t w s

def extraWrites (c : Bool) (F m n : ℕ) :=
  if c then bothWrites (shift F m n) m n else ∅

theorem extra_sub : extraWrites c F m n ⊆ writes c F m n := by
  cases c
  · exact Finset.empty_subset _
  · exact both_sub

theorem extra_frame (fr : SameOutside (extraWrites c F m n) s u) :
    SameOutside (bothWrites (shift F m n) m n) s u := by
  cases c
  · exact fr.mono (Finset.empty_subset _)
  · exact fr

theorem extra_exact (low : 257 < F)
    (out : WarmClear.Result (bases p F m n) (shift F m n) b B t w s)
    (fields : WarmTargets.Widths b B t) (rank : c = true → LinearIndependent ℚ B.col) :
    ∃ u, ExactRun (window F m n b) (extra c) s u (extraTicks c m n) (extraWrites c F m n) ∧
      u 213 = (cursor c F m n : ℤ) ∧ (c = true → CachePair F B t w u) := by
  cases c
  · exact ⟨s, ⟨Steps.skip _ _, SameOutside.refl _ _, prefixIn_skip _ _⟩, out.next, by simp⟩
  · obtain ⟨v, path, data⟩ := WarmClear.Caches.both_exact (by unfold shift; omega)
      out fields.matrix (rank rfl)
    exact ⟨v, WarmClear.Caches.widen path le_rfl (cache_width F m n b), data.next,
      fun _ => ⟨data.left, data.right⟩⟩

theorem restore_sub : restored ⊆ scratch := by
  intro i hi
  simp only [restored, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_scratch]
  omega

theorem restore_frame (fr : SameOutside restored s u) (F m n : ℕ) :
    SameOutside (bothWrites (shift F m n) m n) s u := by
  apply fr.mono
  intro i hi
  simp only [restored, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_both]
  omega

theorem CachePair.keep (a : CachePair F B t w s) (low : 257 < F)
    (fr : SameOutside restored s u) : CachePair F B t w u := by
  have top := (order F m n).1.trans (order F m n).2.1
  unfold stop at top
  refine ⟨WarmClear.Caches.keep_cache a.first ?_, WarmClear.Caches.keep_cache a.second ?_⟩
  all_goals
    intro i hi _
    apply fr
    simp only [restored, Finset.mem_insert, Finset.mem_singleton]
    simp only [rightCache, leftCache] at hi
    omega

theorem cache_regs (low : 257 < F) (fr : SameOutside (bothWrites (shift F m n) m n) s u)
    (i : ℕ) (hi : 200 ≤ i ∧ i ≤ 209 ∨ 217 ≤ i ∧ i ≤ 219 ∨ 232 ≤ i ∧ i ≤ 234) :
    u i = s i := by
  have le := (order F m n).1.trans (order F m n).2.1
  unfold stop at le
  apply fr
  rw [mem_both]
  omega

/-- A single transport lemma covers both the empty continuation and the
two real Gram calls, including the final port and movement calculations. -/
theorem retained (low : 257 < F)
    (lay : WarmTargets.Layout (warmWindow F m n b) (bases p F m n) m n)
    (out : WarmClear.Result (bases p F m n) (shift F m n) b B t w s)
    (ptr : Pointers p F m n s) (fr : SameOutside (bothWrites (shift F m n) m n) s u)
    (ports : Ports p (cursor c F m n) m n u) (moves : u 224 = (CanonRows.nextFree p m n : ℤ))
    (next : u 213 = (cursor c F m n : ℤ))
    (cached : c = true → CachePair F B t w u) : Output c p F b B t w u := by
  have old := cache_regs low fr
  have high := low.trans_le (order F m n).1
  have le := (order F m n).2.1
  have eq (i : ℕ) (h : 257 < i) (lt : i < (warmWindow F m n b).hi) : u i = s i :=
    WarmClear.Caches.keep_old fr i h (lt.trans_le le)
  have regs := out.warm.regs
  have src := out.warm.input
  have tl := lay.tape.low
  have th := lay.tape.high
  have last := WarmClear.limit_eq (shift F m n) m n
  have ll : 257 < leftBase (shift F m n) n := high.trans_le (Nat.le_add_right ..)
  have lr : 257 < rightBase (shift F m n) m n := by rw [rightBase, WarmClear.after_eq]; omega
  refine ⟨ports, moves, ptr.keep (fun i hi => old i (.inr hi)), next, (old _ (by decide)).trans out.height,
    ⟨⟨⟨(old _ (by decide)).trans regs.base, (old _ (by decide)).trans regs.len⟩,
      (old _ (by decide)).trans regs.matrix, (old _ (by decide)).trans regs.target,
      (old _ (by decide)).trans regs.left, (old _ (by decide)).trans regs.right,
      (old _ (by decide)).trans regs.count⟩,
      ⟨src.matrix.keep ?_, src.target.keep ?_, fun i => (eq _ (by omega) (by omega)).trans (src.tape i)⟩,
      out.warm.left.keep ?_, out.warm.right.keep ?_, out.warm.leftBits, out.warm.rightBits⟩,
    fun i => (WarmClear.Caches.keep_old fr _ (by omega) (by omega)).trans (out.shift i),
    WarmClear.Caches.cleared_keep fr ll (WarmClear.Caches.left_end ..) out.left,
    WarmClear.Caches.cleared_keep fr lr (WarmClear.Caches.right_end ..) out.right, cached⟩
  · exact fun i l r => eq i (lay.matrix.low.trans_le l) (r.trans_le lay.matrix.high)
  · exact fun i l r => eq i (lay.target.low.trans_le l) (r.trans_le lay.target.high)
  · exact fun i l r => eq i (lay.left.low.trans_le l) (r.trans_le lay.left.high)
  · exact fun i l r => eq i (lay.right.low.trans_le l) (r.trans_le lay.right.high)

theorem return_exact (room : Room (window F m n b) p F m n)
    (lay : WarmTargets.Layout (warmWindow F m n b) (bases p F m n) m n)
    (out : WarmClear.Result (bases p F m n) (shift F m n) b B t w s)
    (ptr : Pointers p F m n s) (fields : WarmTargets.Widths b B t)
    (rank : c = true → LinearIndependent ℚ B.col) :
    ∃ u, ExactRun (window F m n b) (.seq (extra c) restore) s u
      (extraTicks c m n + 13) (writes c F m n) ∧ Output c p F b B t w u := by
  have low : 257 < F := (by decide : 257 < 265).trans_le room.low
  obtain ⟨v, calls, next, pair⟩ := extra_exact low out fields rank
  have fr := extra_frame calls.frame
  have old := cache_regs low fr
  obtain ⟨u, last, ports, moves⟩ := restore_exact room (ptr.keep fun i hi => old i (.inr hi))
    ((old _ (by decide)).trans out.warm.regs.len) ((old _ (by decide)).trans out.height)
    next (cursor_bounds c F m n).2
  exact ⟨u, (calls.enlarge extra_sub).seq (last.enlarge (Finset.Subset.trans restore_sub scratch_sub)),
    retained low lay out ptr (fr.trans (restore_frame last.frame F m n)) ports moves
      ((last.frame _ (by decide)).trans next) (fun h => (pair h).keep low last.frame)⟩

#print axioms extra_exact
#print axioms retained
#print axioms return_exact
end CVPRelease.HotSetup
