import ExactCVP.ReleaseTurnWinnerAdapters

/-! # The complete update, including the physical winner and the restored bank -/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open ScoreRAM (Traced scoreWidth score_bits)
open ScoreFold (Reply Row advance value)
open GroupWinner (Resident)
open CVPBase.Distance (key squared)

variable {m n w F p q d : ℕ} {W : Window} {B : Basis m n} {t : Fin m → ℚ}
  {s u : Memory} {old : Reply n} {x z : Row n}

/-- The prefix footprint includes 220. The final frame additionally
protects that word. The physical candidate address remains available in 214. -/
structure Post (F w p q : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (old : Reply n) (z : Row n) (s u : Memory) : Prop where
  frame : SameOutside writes s u
  restore : u 220 = s 220
  shadow : u 209 = s 220
  echo : u 217 = u 170
  frontier : u 212 = (F : ℤ)
  free : u 225 = (F : ℤ)
  incoming : u 214 = s 217
  data : Data F w p q B t u
  cache : Incumbent F w B t (advance B t old (some z)) u
  source : ∃ x, advance B t old (some z) = some x ∧ (old = some x ∨ x = z)

namespace Post

variable (out : Post F w p q B t old z s u)
include out

theorem finalFrame : SameOutside (writes.erase 220) s u := by
  intro i hi
  by_cases eq : i = 220
  · exact eq.symm ▸ out.restore
  exact out.frame i (fun mem => hi (Finset.mem_erase.mpr ⟨eq,mem⟩))

theorem saved_width : bits (u 209) = bits (s 220) ∧ bits (u 220) = bits (s 220) :=
  ⟨congrArg bits out.shadow,congrArg bits out.restore⟩

theorem preserved :
    (∀ i, 100 ≤ i → i < 200 → (i < 169 ∨ 171 < i) → u i = s i) ∧
    (∀ i, 220 ≤ i → i < 256 → u i = s i) ∧ (∀ i, 257 ≤ i → u i = s i) := by
  refine ⟨bank out.frame,?_,high out.frame⟩
  intro i lo hi
  rcases lo.eq_or_lt with rfl | gt
  · exact out.restore
  · exact upper out.frame i gt hi

theorem read_eq : read n u = advance B t old (some z) := out.cache.read_eq

theorem improve : value (read n u) = OnlineLimit.improve B t (value old) (some z.2) :=
  (congrArg value out.read_eq).trans (OnlineLimit.agrees B t old (some z))

theorem invariant : Invariant F w B t (OnlineLimit.improve B t (value old) (some z.2)) u :=
  ⟨_,out.cache,OnlineLimit.agrees B t old (some z)⟩

theorem witness :
    ∃ x : Row n, (old = some x ∨ x = z) ∧
      OnlineLimit.improve B t (value old) (some z.2) = some x.2 ∧
      u 169 = 1 ∧ u 170 = (x.1 : ℤ) ∧ u 171 = key B t x.2 ∧
      Resident F w u x ∧ bits (u 171) ≤ scoreWidth w m n := by
  obtain ⟨x,eq,origin⟩ := out.source
  have cache := out.cache
  rw [eq] at cache
  have row := cache.row x rfl
  refine ⟨x,origin,?_,cache.tag,cache.ptr,cache.val,row,?_⟩
  · rw [← out.improve,out.read_eq,eq]; rfl
  · rw [cache.val]; exact score_bits out.data.hx out.data.hv row.fit

/-- The split records a strict inequality for every earlier occurrence. -/
theorem first {past : List (Reply n)} (history : ScoreFold.First B t past old) :
    ScoreFold.First B t (past ++ [some z]) (read n u) := by
  rw [out.read_eq]
  exact history.snoc _

/-- Without an intervening trial the next visit sees the winner itself.
No reload, clearing or assumption about scorer scratch is needed. -/
theorem revisit :
    ∃ x, advance B t old (some z) = some x ∧
      Args F w p q B t x u ∧ Incumbent F w B t (some x) u := by
  obtain ⟨x,eq,_⟩ := out.source
  have c := out.cache
  rw [eq] at c
  exact ⟨x,eq,⟨out.data,out.echo.trans c.ptr,c.row x rfl,out.free⟩,c⟩

end Post

theorem Post.install (out : Post F w p q B t none z s u) : Incumbent F w B t (some z) u :=
  out.cache

theorem Post.retain (out : Post F w p q B t (some x) z s u)
    (inc : Incumbent F w B t (some x) s) (le : squared B t x.2 ≤ squared B t z.2) :
    Incumbent F w B t (some x) u ∧ u 169 = s 169 ∧ u 170 = s 170 ∧ u 171 = s 171 := by
  have c := out.cache
  rw [advance,Tiny.score_eq,Tiny.score_eq,ite_eq_right (not_lt.mpr le)] at c
  exact ⟨c,c.tag.trans inc.tag.symm,c.ptr.trans inc.ptr.symm,c.val.trans inc.val.symm⟩

theorem Post.replace (out : Post F w p q B t (some x) z s u)
    (inc : Incumbent F w B t (some x) s) (lt : squared B t z.2 < squared B t x.2) :
    Incumbent F w B t (some z) u ∧ u 171 < s 171 := by
  have c := out.cache
  rw [advance,Tiny.score_eq,Tiny.score_eq,ite_eq_left lt] at c
  refine ⟨c,?_⟩
  rw [c.val,inc.val]
  exact (CVPBase.Distance.key_lt_iff B t _ _).mpr lt

theorem run_exact (h : Args W.hi w p q B t z s) (inc : Incumbent W.hi w B t old s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (saved : bits (s 220) ≤ (W.env 0).width) :
    ∃ u, Traced W text s u (ticks m old z) writes (accesses p q B t old z) ∧
      Post W.hi w p q B t old z s u := by
  have fit := Nat.le_of_succ_le wide
  obtain ⟨a,head,inputs,prev,cand,save,addr⟩ := header_exact (W := W) h inc fit saved
  obtain ⟨b,call,win⟩ := ScoreFold.update_exact inputs prev cand wide
  obtain ⟨x,chosen,row,origin⟩ := selected inc h.row
  rw [chosen] at win
  have on : b 215 = 1 := (cand.keep call.frame).tag
  have temp := (call.frame 209 (by decide)).trans save
  have free := ((head.frame.union_trans call.frame) 225 (by decide)).trans h.free
  obtain ⟨u,back,tag,ptr,val,frontier,restore⟩ :=
    commit_exact h.data.room on win free fit (by rw [temp]; exact saved)
  have start := (head.enlarge (show headerWrites ⊆ writes from
    Finset.subset_union_left.trans Finset.subset_union_left)).seq
    (call.enlarge (Finset.subset_union_right.trans Finset.subset_union_left))
  have tr := start.seq (back.enlarge Finset.subset_union_right)
  have echo := ((back.frame 217 (by decide)).trans (win.payload x rfl).1).trans ptr.symm
  refine ⟨u,tr,tr.frame,restore.trans temp,(back.frame 209 (by decide)).trans temp,echo,
    frontier,(back.frame 225 (by decide)).trans free,
    ((call.frame.union_trans back.frame) 214 (by decide)).trans addr,
    h.data.frame tr.frame,?_,x,chosen,origin⟩
  rw [chosen]
  exact .present tag ptr val (preserve_row row tr.frame)

/-- d is an allowance for the caller's saved word, which can always be
chosen as its actual signed magnitude width. -/
def window (F w d m n : ℕ) := ScoreRAM.window F (max w d) m n

theorem path (h : Args F w p q B t z s) (inc : Incumbent F w B t old s)
    (save : bits (s 220) ≤ d) :
    ∃ u, Traced (window F w d m n) text s u (ticks m old z) writes (accesses p q B t old z) ∧
      Post F w p q B t old z s u := by
  have width := ScoreRAM.window_fits F (max w d) m n
  unfold scoreWidth ScoreRAM.dotWidth at width
  apply run_exact (W := window F w d m n) h inc
  · unfold scoreWidth ScoreRAM.dotWidth window; omega
  · unfold window; omega

theorem contract (h : Args F w p q B t z s) (inc : Incumbent F w B t old s)
    (save : bits (s 220) ≤ d) :
    Runs (window F w d m n) text s (ticks m old z) writes (Post F w p q B t old z s) ∧
    PrefixIn text s (ticks m old z) writes ∧ Edge.Observed text s (accesses p q B t old z) := by
  obtain ⟨_,tr,out⟩ := path h inc save
  exact ⟨tr.runs out,tr.writes,tr.accesses⟩

#print axioms Post.finalFrame
#print axioms Post.saved_width
#print axioms Post.revisit
#print axioms Post.preserved
#print axioms Post.improve
#print axioms Post.witness
#print axioms Post.first
#print axioms Post.install
#print axioms Post.retain
#print axioms Post.replace
#print axioms run_exact
#print axioms path
#print axioms contract

end CVPRelease.TurnWinner
