import ExactCVP.ReleaseGroupWinnerAccess

/-! # First installation, stable ties and strict replacements -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory Program State)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose (Runs)
open ScoreFold (Row advance)
open ScoreRAM (score_lt_iff)
open Spec (Basis)
open CVPBase.Distance (key)

variable {m n w F L p q j i v : ℕ} {c : Schedule} {B : Basis m n} {t : Fin m → ℚ}
  {x z : Row n} {s u : Memory} {P : Program} {a : State}

theorem Post.install (out : Post c F w p q v j i B t none z s u) :
    Incumbent F w B t (some z) u := out.cache

theorem Post.retain (out : Post c F w p q v j i B t (some x) z s u)
    (inc : Incumbent F w B t (some x) s) (le : Tiny.score B t x.2 ≤ Tiny.score B t z.2) :
    Incumbent F w B t (some x) u ∧ u 183 = s 183 ∧ u 184 = s 184 ∧ u 185 = s 185 := by
  have cache := out.cache
  rw [advance, ite_eq_right (not_lt.mpr le)] at cache
  exact ⟨cache, cache.1.trans inc.1.symm, cache.2.1.trans inc.2.1.symm,
    cache.2.2.1.trans inc.2.2.1.symm⟩

theorem Post.replace (out : Post c F w p q v j i B t (some x) z s u)
    (inc : Incumbent F w B t (some x) s) (lt : Tiny.score B t z.2 < Tiny.score B t x.2) :
    Incumbent F w B t (some z) u ∧ u 185 < s 185 := by
  have cache := out.cache
  rw [advance, ite_eq_left lt] at cache
  refine ⟨cache,?_⟩
  rw [cache.2.2.1, inc.2.2.1]
  exact (score_lt_iff B t _ _).mpr lt

/-- The first row is installed even when its key exceeds the old zero. -/
theorem first_install (h : Args c F w p q v j i B t z s)
    (tag : s 183 = 0) (ptr : s 184 = 0) (val : s 185 = 0) :
    Runs (window c F w m n v (j+i+1)) text s (m*(10*n+17)+32) writes (fun u =>
      u 183 = 1 ∧ u 184 = s 214 ∧ u 185 = key B t z.2 ∧ Resident F w u z ∧
      Restored c F n v j i u ∧ u 135 = s 135) := by
  obtain ⟨_,tr,out⟩ := path (old := none) h ⟨tag,ptr,val⟩
  rw [ticks_empty] at tr
  obtain ⟨on,addr,k,row⟩ := out.install
  exact tr.runs ⟨on,addr.trans h.ptr.symm,k,row,out.restored,out.balance⟩

/-- Equal scores leave the exact triple in place. The loop counters
still advance, including on the last group and at nonzero placements. -/
theorem no_move (h : Args c F w p q v j i B t z a.mem)
    (inc : Incumbent F w B t (some x) a.mem) (tie : Tiny.score B t z.2 = Tiny.score B t x.2)
    (live : a.halted = false) (here : At P a.pc (code a.pc)) (limit : a.pc+65 ≤ L) :
    ∃ b, Paid c F L w m n v (j+i+1) P a b (m*(10*n+17)+31) (accesses p q B t (some x) z) ∧
      Post c F w p q v j i B t (some x) z a.mem b.mem ∧
      Incumbent F w B t (some x) b.mem ∧ b.mem 183 = a.mem 183 ∧
      b.mem 184 = a.mem 184 ∧ b.mem 185 = a.mem 185 := by
  obtain ⟨b,exec,post⟩ := placed h inc live here limit
  rw [ticks_present] at exec
  exact ⟨b,exec,post,post.retain inc tie.ge⟩

/-- A better candidate changes the cached address to the actual argument
and strictly decreases the integer key. -/
theorem strict_improvement (h : Args c F w p q v j i B t z s)
    (inc : Incumbent F w B t (some x) s) (lt : Tiny.score B t z.2 < Tiny.score B t x.2) :
    Runs (window c F w m n v (j+i+1)) text s (m*(10*n+17)+31) writes (fun u =>
      u 183 = 1 ∧ u 184 = s 214 ∧ u 185 = key B t z.2 ∧ u 185 < s 185 ∧
      Resident F w u z ∧ Restored c F n v j i u ∧ u 135 = s 135) := by
  obtain ⟨_,tr,out⟩ := path h inc
  rw [ticks_present] at tr
  obtain ⟨⟨on,addr,k,row⟩,better⟩ := out.replace inc lt
  exact tr.runs ⟨on,addr.trans h.ptr.symm,k,better,row,out.restored,out.balance⟩

#print axioms Post.install
#print axioms Post.retain
#print axioms Post.replace
#print axioms first_install
#print axioms no_move
#print axioms strict_improvement

end CVPRelease.GroupWinner
