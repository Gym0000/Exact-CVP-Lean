import ExactCVP.ReleaseSpineRiseStep

/-! # Consumption in decreasing chronological order, including the exit transfer -/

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

variable {k : ℕ}

def roundTicks (fs : List (Frame n)) (i : ℕ) := 1 + ticks fs i + 2

/-- Fuel for a prefix of length k, consumed from the right. -/
def fuel (fs : List (Frame n)) (k : ℕ) : ℕ :=
  Nat.rec 3 (fun i prev => roundTicks fs i + prev) k

theorem fuel_zero (fs : List (Frame n)) : fuel fs 0 = 3 := rfl
theorem fuel_succ (fs : List (Frame n)) (k : ℕ) :
    fuel fs (k+1) = roundTicks fs k + fuel fs k := rfl

def arrival (fs : List (Frame n)) (k i : ℕ) := fuel fs k - fuel fs (i+1)

theorem fuel_mono (fs : List (Frame n)) : StrictMono (fuel fs) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [fuel_succ, roundTicks]
  omega

theorem arrival_top (fs : List (Frame n)) (k : ℕ) : arrival fs (k+1) k = 0 := Nat.sub_self _

theorem arrival_more (fs : List (Frame n)) (lt : i < k) :
    arrival fs (k+1) i = roundTicks fs k + arrival fs k i := by
  have le := (fuel_mono fs).monotone (show i+1 ≤ k from lt)
  unfold arrival; rw [fuel_succ fs k]; omega

theorem arrival_next (fs : List (Frame n)) (lt : i+1 < k) :
    arrival fs k (i+1) + roundTicks fs (i+1) = arrival fs k i := by
  have le := (fuel_mono fs).monotone (show i+1+1 ≤ k from lt)
  unfold arrival; rw [fuel_succ fs (i+1)] at le ⊢; omega

theorem arrival_end (fs : List (Frame n)) (pos : 0 < k) :
    arrival fs k 0 + roundTicks fs 0 + 3 = fuel fs k := by
  have le := (fuel_mono fs).monotone (show 0+1 ≤ k from pos)
  unfold arrival; rw [fuel_succ fs 0, fuel_zero] at le ⊢; omega

def stepBound (n : ℕ) := 54 + 7*lengthBound n + 6*depthBound n
def loopBound (n : ℕ) := (n+1)*(stepBound n+3)+3

theorem ticks_zero (fs : List (Frame n)) : ticks fs 0 = 31 := rfl

theorem ticks_succ (hi : i+1 < fs.length) :
    ticks fs (i+1) = 54 + 7*(2*n-1).size + 6*depth n fs[i].result.index := by
  rw [ticks, optTicks_succ (by omega : i < fs.length), parent_count]
  omega

theorem ticks_le (h : Schedule sq p fs b) (hi : i < fs.length) : ticks fs i ≤ stepBound n := by
  cases i with
  | zero => rw [ticks_zero, stepBound]; omega
  | succ i =>
    have dep := depth_le (h.index (show i < fs.length by omega)).2
    have len := log_le n
    rw [ticks_succ hi, stepBound]
    omega

theorem fuel_le (h : Schedule sq p fs b) (hk : k ≤ fs.length) :
    fuel fs k ≤ k*(stepBound n+3)+3 := by
  induction k with
  | zero => simp [fuel_zero]
  | succ k ih =>
    have step := ticks_le h (show k < fs.length from hk)
    have prev := ih (by omega)
    rw [fuel_succ, roundTicks, Nat.succ_mul]
    omega

theorem loop_le (h : Schedule sq p fs b) (hk : k ≤ fs.length) :
    fuel fs k ≤ loopBound n :=
  (fuel_le h hk).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hk.trans h.length)) _)

/-- Actual memory thread. The back edge writes 1 in the compiler cell.
Each constructor consumes exactly one record, apart from the exit case. -/
inductive Walk (W : Window) (d : ℕ) (p : Fraction) (fs : List (Frame n)) :
    ℕ → Memory → Memory → Prop
  | done {u : Memory} (empty : Ready d p fs 0 u) : Walk W d p fs 0 u (u.update ctl 1)
  | pop {j : ℕ} {hj : j < fs.length} {u w v : Memory} (one : Step W d p fs j hj u w)
      (rest : Walk W d p fs j (w.update ctl 1) v) : Walk W d p fs (j+1) u v

theorem walk (h : Schedule sq p fs b) (high : 257 ≤ d) (hk : k ≤ fs.length)
    (rd : Ready d p fs k u) : ∃ v, Walk (window d n b) d p fs k u v := by
  induction k generalizing u with
  | zero => exact ⟨_,.done rd⟩
  | succ j ih =>
    obtain ⟨w, one⟩ := step h high (show j < fs.length from hk) rd
    obtain ⟨v, rest⟩ := ih (by omega) (one.result.ready.control high)
    exact ⟨v, .pop one rest⟩

theorem Walk.path (hist : Walk W d p fs k u v) (h : Schedule sq p fs b) (room : Room W n b) :
    Path W d (top d k) writes loop u v (fuel fs k) := by
  induction hist with
  | @done u rd =>
    have zero : u 218 = 0 := rd.count
    exact Path.done (r := r[218]) room.reg (by decide) (by change ¬ 0 < u 218; omega)
      (by change bits (u 218) ≤ _; rw [zero]; exact Nat.zero_le _)
  | @pop j hj u w v one _ ih =>
    have count := one.ready.count
    have pos : 0 < u 218 := by omega
    have wd : bits (u 218) ≤ (W.env 0).width := by rw [count]; exact room.rank (hj.trans_le h.length)
    have left : d ≤ lower d j := by unfold lower top; split <;> omega
    exact Path.more (r := r[218]) room.reg (by decide) pos wd
      (one.path.widen left le_rfl) (ih.widen le_rfl (by rw [SpineRAM.top_succ]; omega))

theorem Result.control {hj : j < fs.length} (r : Result d p fs j hj v) (high : 257 ≤ d) :
    Result d p fs j hj (v.update ctl 1) := by
  have fr := (SameOutside.refl armWrites v).update (show ctl ∈ armWrites by decide) 1
  refine ⟨r.loaded.keep fr, ⟨?_,?_⟩, keep_rows high r.rows (fr.mono arm_sub)⟩
  · intro hz
    obtain ⟨a,b,c⟩ := r.choice.original hz
    exact ⟨by simp [Finsupp.update_apply, show ctl = 256 from rfl, a],
      by simp [Finsupp.update_apply, show ctl = 256 from rfl, b],
      by simp [Finsupp.update_apply, show ctl = 256 from rfl, c]⟩
  · intro i eq hi
    obtain ⟨a,b,c⟩ := r.choice.emit i eq hi
    simp [Scaled,Finsupp.update_apply,show ctl = 256 from rfl,a,b,c]

theorem Walk.finish (hist : Walk W d p fs k u v) (high : 257 ≤ d) :
    Ready d p fs 0 v ∧ (0 < k → ∀ hz : 0 < fs.length, Result d p fs 0 hz v) := by
  induction hist with
  | done rd => exact ⟨rd.control high,fun lt => (Nat.lt_irrefl _ lt).elim⟩
  | @pop j hj u w v one rest ih =>
    refine ⟨ih.1,fun _ hz => ?_⟩
    cases j with
    | zero =>
      cases rest with
      | done => exact (one.result.control high).control high
    | succ j => exact ih.2 (Nat.succ_pos j) hz

theorem Walk.runs (hist : Walk W d p fs k u v) (h : Schedule sq p fs b) (room : Room W n b)
    (high : 257 ≤ d) (hk : k ≤ fs.length) :
    Runs W loop u (loopBound n) writes (fun z => Walk W d p fs k u z ∧ Ready d p fs 0 z) := by
  have tr := hist.path h room
  exact ⟨v, _, tr.steps, loop_le h hk, ⟨hist, (hist.finish high).1⟩, tr.frame, tr.writes⟩

#print axioms fuel
#print axioms arrival
#print axioms loopBound
#print axioms walk
#print axioms Walk.path
#print axioms Walk.runs

end CVPRelease.SpineRise
