import ExactCVP.ReleaseGroupWinnerFinish

/-! # Exact group execution with one witness for memory, writes and accesses -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open ScoreRAM (Traced scoreWidth score_bits)
open ScoreFold (Reply Row value advance updateWrites)
open CVPBase.Distance (key)

variable {m n w F p q j i v : ℕ} {W : Window} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {old : Reply n} {z : Row n} {c : Schedule}

/-- The cache can be used directly as an incumbent at the next call.
The source equation records the exact occurrence that won. -/
structure Post (c : Schedule) (F w p q v j i : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (old : Reply n) (z : Row n) (s u : Memory) : Prop where
  frame : SameOutside writes s u
  restored : Restored c F n v j i u
  data : Data F w p q B t u
  cache : Incumbent F w B t (advance B t old (some z)) u
  source : ∃ x, advance B t old (some z) = some x ∧ (old = some x ∨ x = z)

namespace Post

variable (h : Post c F w p q v j i B t old z s u)
include h

theorem balance : u 135 = s 135 := h.frame _ (by decide)

theorem unchanged (a : ℕ) (lo : 135 ≤ a) (hi : a < 200)
    (index : a ≠ 172) (frontier : a ≠ 173) (cache : a < 183 ∨ 186 < a) :
    u a = s a := bank h.frame a lo hi index frontier cache

theorem arrays (a : ℕ) (lo : 265 ≤ a) : u a = s a := high h.frame a (by omega)

theorem control (a : Args c F w p q v j i B t z s) : Control c F n v (j+1) i u :=
  ⟨(h.frame 111 (by decide)).trans a.free, h.data.cols,
    (h.frame 178 (by decide)).trans a.count, (h.frame 188 (by decide)).trans a.param,
    h.restored.index, h.restored.remaining⟩

theorem read_eq : read n u = advance B t old (some z) := h.cache.read_eq

theorem improve : value (read n u) = OnlineLimit.improve B t (value old) (some z.2) :=
  (congrArg value h.read_eq).trans (OnlineLimit.agrees B t old (some z))

theorem invariant : Invariant F w B t (OnlineLimit.improve B t (value old) (some z.2)) u :=
  ⟨_,h.cache,OnlineLimit.agrees B t old (some z)⟩

/-- The stored address actually holds the winning coordinates. Their
width and the derived key width are both available to a subsequent call. -/
theorem witness :
    ∃ x : Row n, (old = some x ∨ x = z) ∧
      OnlineLimit.improve B t (value old) (some z.2) = some x.2 ∧
      u 183 = 1 ∧ u 184 = (x.1 : ℤ) ∧ u 185 = key B t x.2 ∧
      Resident F w u x ∧ bits (u 185) ≤ scoreWidth w m n := by
  obtain ⟨x,eq,origin⟩ := h.source
  have cache := h.cache
  rw [eq] at cache
  obtain ⟨tag,ptr,val,row⟩ := cache
  refine ⟨x,origin,?_,tag,ptr,val,row,?_⟩
  · rw [← h.improve, h.read_eq, eq]
    rfl
  · rw [val]
    exact score_bits h.data.hx h.data.hv row.fit

end Post

/-- Both composition boundaries use the actual intermediate memories.
The tighter early frame preserves the counter operands until their last reads. -/
theorem run_exact (h : Args c W.hi w p q v j i B t z s)
    (inc : Incumbent W.hi w B t old s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (counters : controlWidth c v (j+i+1) ≤ (W.env 0).width) :
    ∃ u, Traced W text s u (ticks m old z) writes (accesses p q B t old z) ∧
      Post c W.hi w p q v j i B t old z s u := by
  have fit := Nat.le_of_succ_le wide
  obtain ⟨a,head,inputs,prev,cand⟩ := header_exact (W := W) h inc fit
  obtain ⟨b,call,win⟩ := ScoreFold.update_exact inputs prev cand wide
  obtain ⟨x,chosen,row,origin,_⟩ := selected inc h.row
  rw [chosen] at win
  have on : b 215 = 1 := (cand.keep call.frame).tag
  obtain ⟨d,save,tag,ptr,val⟩ := save_exact h.data.room on win fit
  have control := h.control.before_finish ((head.frame.union_trans call.frame).union_trans save.frame)
  have one : d 215 = 1 := (save.frame 215 (by decide)).trans on
  have dim : n ≤ W.hi := (Nat.le_add_left ..).trans h.row.finish
  obtain ⟨u,finish,restored⟩ := finish_exact (W := W) h.data.room dim one control counters
  have start := (head.enlarge (show headerWrites ⊆ writes from
    Finset.subset_union_left.trans Finset.subset_union_left)).seq
    (call.enlarge (Finset.subset_union_right.trans Finset.subset_union_left))
  have stop := (save.enlarge (show saveWrites ⊆ writes from
    Finset.subset_union_left.trans Finset.subset_union_right)).seq
    (finish.enlarge (Finset.subset_union_right.trans Finset.subset_union_right))
  have path := start.seq stop
  refine ⟨u,path,path.frame,restored,h.data.frame path.frame,?_,x,chosen,origin⟩
  rw [chosen]
  exact ⟨(finish.frame 183 (by decide)).trans tag, (finish.frame 184 (by decide)).trans ptr,
    (finish.frame 185 (by decide)).trans val, row.frame path.frame⟩

/-- This window keeps the real frontier as its exclusive high endpoint.
The extra bit covers the signed subtraction in the strict comparison. -/
def window (c : Schedule) (F w m n v groups : ℕ) : Window :=
  ⟨265,F,scoreWidth w m n + 1 + controlWidth c v groups,by decide⟩

theorem path (h : Args c F w p q v j i B t z s) (inc : Incumbent F w B t old s) :
    ∃ u, Traced (window c F w m n v (j+i+1)) text s u (ticks m old z)
      writes (accesses p q B t old z) ∧ Post c F w p q v j i B t old z s u :=
  run_exact (W := window c F w m n v (j+i+1)) h inc
    (by simp only [window, Window.env]; omega) (by simp only [window, Window.env]; omega)

theorem contract (h : Args c F w p q v j i B t z s) (inc : Incumbent F w B t old s) :
    Runs (window c F w m n v (j+i+1)) text s (ticks m old z) writes
      (Post c F w p q v j i B t old z s) ∧
    PrefixIn text s (ticks m old z) writes ∧
    Edge.Observed text s (accesses p q B t old z) := by
  obtain ⟨_,tr,post⟩ := path h inc
  exact ⟨tr.runs post,tr.writes,tr.accesses⟩

#print axioms Post.balance
#print axioms Post.unchanged
#print axioms Post.arrays
#print axioms Post.control
#print axioms Post.read_eq
#print axioms Post.improve
#print axioms Post.invariant
#print axioms Post.witness
#print axioms run_exact
#print axioms path
#print axioms contract

end CVPRelease.GroupWinner
