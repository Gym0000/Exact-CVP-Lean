import ExactCVP.ReleaseSpineRiseProjection

/-! # Public port widths and direct safety statements about real fetches -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

variable {hj : j < fs.length}

/-- Nothing outside the three live ports and the committed table needs
to survive an intervening client. In particular the next invocation may
see entirely different scratch, descriptor and forest argument words. -/
theorem Ready.restore (rd : Ready d p fs k u)
    (ports : ∀ r, r = 205 ∨ r = 217 ∨ r = 218 → v r = u r)
    (rows : ∀ r, d ≤ r → r < top d fs.length → v r = u r) :
    Ready d p fs k v := by
  refine ⟨⟨(ports _ (by decide)).trans rd.rank,(ports _ (by decide)).trans rd.ptr,
    (ports _ (by decide)).trans rd.count⟩,?_⟩
  intro i hi t
  have lt : t.val < 6 := t.isLt
  exact (rows (top d i + t.val) (by unfold top; omega) (by unfold top; omega)).trans (rd.rows i hi t)

theorem Result.pair_bound (r : Result d p fs j hj v) (h : Schedule sq p fs b) :
    Fits b (inputPair v) ∧ Fits (2*b+depthBound n+1) (targetPair v) := by
  refine ⟨by rw [r.loaded.pair]; exact h.fields j hj, ?_⟩
  cases j with
  | zero =>
    obtain ⟨num,den,_⟩ := r.choice.original rfl
    constructor <;> simp [targetPair,num,den]
  | succ i => exact (r.emit h).width

/-- A bound on all published fields, even if the write happened to
reproduce the dirty value that was in that register on entry. -/
theorem Result.published (r : Result d p fs j hj v) (h : Schedule sq p fs b) (L : ℕ)
    (a : ℕ) (port : 170 ≤ a ∧ a ≤ 179 ∨ a = 205 ∨ a = 217 ∨ a = 218) :
    bits (v a) ≤ wordBound n b (address d n L) := by
  let W := window d n b
  have cap := room d n b
  have wide := words_le d n b L
  suffices bits (v a) ≤ (W.env 0).width by exact this.trans (by unfold W; omega)
  have len := h.length
  have pair := (r.pair_bound h).2
  have wt : 2*b+depthBound n+1 ≤ (W.env 0).width :=
    le_trans (by unfold width; omega) cap.wide
  have ld := r.loaded
  have bound := (h.ctx hj).bounded
  have cols := (h.ctx hj).budget
  have cut := fs[j].cut_le
  rcases port with ⟨l,rgt⟩ | rfl | rfl | rfl
  · interval_cases a
    · rw [ld.start]; exact cap.rank (by omega)
    · exact (cap.pair (r.pair_bound h).1).1
    · exact (cap.pair (r.pair_bound h).1).2
    · rw [ld.index]; exact cap.index (h.index hj).2
    · rw [ld.cut]; exact cap.rank (by omega)
    · rw [ld.flag]; split
      · exact Nat.zero_le _
      · exact WarmTargets.one_width W
    · rw [ld.cols]; exact cap.rank (by omega)
    · exact pair.num.trans wt
    · exact pair.den.trans wt
    · rw [r.mode.1]; split
      · exact Nat.zero_le _
      · exact WarmTargets.one_width W
  · rw [ld.rank]; exact cap.rank (by omega)
  · rw [ld.ptr]
    exact address_word (i := top d j) (le_trans (by unfold top; omega)
      (le_max_right 257 (top d (n+1))))
  · rw [ld.count]; exact cap.rank (by omega)

/-- In particular, a negative pointer truncated to a low natural address
is impossible. This is a condition on the signed source before conversion. -/
theorem Placed.load (h : Placed d n b lo hi x P entry z k T L)
    (lt : j < k) (he : e ∈ (run P j entry).support) {dst src : ℕ}
    (get : P[e.pc]? = some (.load dst src)) :
    (lo : ℤ) ≤ e.mem src ∧ e.mem src < (hi : ℤ) ∧
    lo ≤ (e.mem src).toNat ∧ (e.mem src).toNat < hi := by
  have on := (h.exec.inside lt he).1
  have := (h.access j lt e he on _ get).2.1 dst src rfl
  omega

theorem Placed.no_store (h : Placed d n b lo hi x P entry z k T L)
    (lt : j < k) (he : e ∈ (run P j entry).support) (dst src : ℕ) :
    P[e.pc]? ≠ some (.store dst src) := by
  intro get
  exact (h.access j lt e he (h.exec.inside lt he).1 _ get).2.2 dst src rfl

theorem Visit.load (h : Visit d b p fs j hj P entry z L)
    (lt : i < ticks fs j) (he : e ∈ (run P i entry).support) {dst src : ℕ}
    (get : P[e.pc]? = some (.load dst src)) :
    (top d j : ℤ) ≤ e.mem src ∧ e.mem src < (top d (j+1) : ℤ) ∨
    ∃ a, j = a+1 ∧ (top d a+1 : ℤ) ≤ e.mem src ∧ e.mem src < (top d a+4 : ℤ) := by
  obtain ⟨t,arm,dispatch⟩ := h.dispatch
  have on := (h.placed.exec.inside lt he).1
  by_cases early : i < 25
  · exact .inl ((dispatch.currentReads i early e he on _ get).2.1 dst src rfl)
  have later : e ∈ (run P (i-25) t).support := by
    rw [show i = 25+(i-25) by omega, LinftySVP.Algorithm.run_add,dispatch.reach,PMF.pure_bind] at he
    exact he
  have tail := (dispatch.earlierReads (i-25) (by unfold ticks at lt; omega)
    e later on _ get).2.1 dst src rfl
  cases j with
  | zero =>
    change (d : ℤ) ≤ e.mem src ∧ e.mem src < (d : ℤ) at tail
    omega
  | succ a =>
    simp only [lower,upper,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat] at tail
    exact .inr ⟨a,rfl,tail⟩

/-- Continuation rule for an arbitrary subsequent deterministic client. -/
theorem Visit.thenLocal (h : Visit d b p fs j hj P entry z L)
    (client : FlagImage.Local P z e T) :
    FlagImage.Local P entry e (timeBound n b (address d n L) (stepBound n)+T) :=
  h.placed.localRun.join client

#print axioms Ready.restore
#print axioms Result.published
#print axioms Placed.load
#print axioms Visit.load

end CVPRelease.SpineRise
