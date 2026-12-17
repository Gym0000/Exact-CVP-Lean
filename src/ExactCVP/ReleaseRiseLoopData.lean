import ExactCVP.ReleaseRiseLoopCode

/-! # The actual spine, its partial laws and counted row layout -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Memory State bits)
open RSA.RAM.Lib
open SpineLaw (Table Rows Width read erase terminal confidence)
open RecPlan (fair)
open CVPBase (gsLengthSq)
open Spine (Frame plan)

variable {m n j l : ℕ} {u v : Memory} {xs : Table}

/-- Static interpretations of the original registers and of the descent.
There is no list field. -/
structure Input (m n : ℕ) where
  A : Spec.Basis m n
  t : Fin m → ℚ
  variance : ℚ
  seed : PickScan.Fraction
  cache : LevelReuse.Cache n
  columns : ℕ
  D : ℤ
  d : ℕ
  a : ℕ

namespace Input
variable (x : Input m n)

noncomputable def frames := plan (gsLengthSq x.A) x.variance n
noncomputable def firstFree := SpineRAM.top x.d x.frames.length

theorem length : 0 < x.frames.length ∧ x.frames.length ≤ n+1 := Spine.length_plan ..

/-- Charge the largest stored raw field. This also handles a cache given only
through Output, with no extra data bound supplied by the caller. -/
noncomputable def fieldBits :=
  Finset.univ.sup fun i : Fin x.frames.length =>
    let p := SpineRAM.actual x.seed i.val x.frames[i.val]
    max (bits p.num) (bits p.den)

noncomputable def dist (j : ℕ) : PMF Table :=
  SpineLaw.finalTable fair x.A x.t (confidence n) (x.frames.drop j).reverse

noncomputable def emit (j : ℕ) (h : j+1 < x.frames.length) : Table → PMF Table :=
  SpineLaw.kernel fair x.A x.t (confidence n) (x.frames[j]'(Nat.lt_of_succ_lt h)) x.frames[j+1]

theorem dist_step (hj : j+1 < x.frames.length) :
    x.dist j = (x.dist (j+1)).bind (x.emit j hj) := by
  unfold dist emit
  rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hj),List.drop_eq_getElem_cons hj]
  exact SpineLaw.final_bind ..

theorem dist_last (last : j+1 = x.frames.length) : x.dist j = PMF.pure terminal := by
  rw [dist, List.drop_eq_getElem_cons (show j < x.frames.length by omega),last,
    List.drop_length, List.reverse_singleton]
  rfl

theorem first : (x.frames[0]'x.length.1) = Spine.call (gsLengthSq x.A) 0 x.variance n := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem x.length.1, ← List.head?_eq_getElem?]
  exact Spine.head_plan ..

theorem rank : (x.frames[0]'x.length.1).remaining = SpineLaw.rank x.A x.variance := by
  rw [x.first, Frame.remaining_eq, Frame.cut, SpineLaw.initial_step]
  rfl

end Input

structure Metadata (x : Input m n) (v : Memory) : Prop where
  ambient : v 160 = (m : ℤ)
  rank : v 161 = (n : ℤ)
  columns : v 162 = (x.columns : ℤ)
  denominator : v 163 = x.D
  records : v 165 = (x.d : ℤ)
  cache : v 166 = (x.a : ℤ)

def Protected (r : ℕ) : Prop := 160 ≤ r ∧ r ≤ 163 ∨ r = 165 ∨ r = 166

variable {x : Input m n} {entry : State}

theorem Metadata.keep (h : Metadata x u) (eq : ∀ i, Protected i → v i = u i) :
    Metadata x v :=
  ⟨(eq _ (by unfold Protected; decide)).trans h.ambient, (eq _ (by unfold Protected; decide)).trans h.rank,
    (eq _ (by unfold Protected; decide)).trans h.columns, (eq _ (by unfold Protected; decide)).trans h.denominator,
    (eq _ (by unfold Protected; decide)).trans h.records, (eq _ (by unfold Protected; decide)).trans h.cache⟩

/-- Entry is the live machine returned by the descent. Its old scratch, child
ports and old allocation cursor are entirely unconstrained. -/
structure Start (x : Input m n) (entry : State) : Prop where
  positive : 0 < n
  high : 257 ≤ x.d
  variance : 0 < x.variance
  value : (x.seed.num : ℚ) / x.seed.den = x.variance
  output : SpineRAM.Output x.a x.d (gsLengthSq x.A) x.variance x.cache x.seed entry.mem
  metadata : Metadata x entry.mem
  clean : Guest.Clean x.firstFree entry.mem
  live : entry.halted = false

theorem Start.schedule (h : Start x entry) :
    SpineRise.Schedule (gsLengthSq x.A) x.seed x.frames x.fieldBits := by
  refine ⟨h.positive, Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg x.A) h.variance,
    by rw [h.value]; exact Spine.head_plan .., x.length.2, ?_⟩
  intro j hj
  let f := fun i : Fin x.frames.length =>
    let p := SpineRAM.actual x.seed i.val x.frames[i.val]
    max (bits p.num) (bits p.den)
  have bd : f ⟨j,hj⟩ ≤ x.fieldBits := Finset.le_sup (f := f) (Finset.mem_univ _)
  exact ⟨(le_max_left ..).trans bd,(le_max_right ..).trans bd⟩

theorem Start.last (h : Start x entry) (hj : j < x.frames.length)
    (eq : j+1 = x.frames.length) : x.frames[j].remaining = 0 := by
  obtain ⟨g,last,_,zero,_⟩ := h.schedule.trace.terminal
  rw [List.getLast?_eq_getElem?, ← eq, Nat.add_sub_cancel, List.getElem?_eq_getElem hj,
    Option.some.injEq] at last
  rw [last,zero]

theorem Start.readback (h : Start x entry) :
    SpineRAM.readBackwards n entry.mem = x.frames.reverse :=
  (SpineLaw.readback h.output h.variance h.value).2

theorem Start.law (h : Start x entry) :
    (x.dist 0).map (read (SpineLaw.rank x.A x.variance)) =
      RecPlan.build fair n (6 + Regime.logarithm n) x.A x.t x.variance := by
  rw [Input.dist, List.drop_zero, ← h.readback]
  exact (SpineLaw.output h.output h.variance h.value x.t (confidence n)).typed

def free (v : ℕ → ℤ) := (v 164).toNat
def base (v : ℕ → ℤ) := (v 167).toNat

/-- The count is in rows, including the case of stride zero. -/
structure Flat (xs : Table) (v : Memory) : Prop where
  addr : v 167 = (base v : ℤ)
  high : 257 ≤ base v
  count : v 168 = (xs.length : ℤ)
  fit : base v + xs.flatten.length ≤ free v
  words : WordsAt v (base v) xs.flatten

def readRows (l : ℕ) (v : ℕ → ℤ) : Rows l :=
  List.ofFn fun i : Fin (v 168).toNat => fun j : Fin l =>
    v (base v + i.val*l + j.val)

theorem Flat.typed (h : Flat xs v) (w : Width l xs) :
    WordsAt v (base v) (ForestArgs.rowWords (read l xs)) ∧
    base v + xs.length * l ≤ free v := by
  have eq := SpineLaw.flatten_erase (read l xs)
  rw [SpineLaw.erase_read w] at eq
  have fit := h.fit
  rw [eq,ForestArgs.rowWords_length,SpineLaw.read,List.length_map] at fit
  exact ⟨eq ▸ h.words,fit⟩

theorem Flat.readback (h : Flat xs v) (w : Width l xs) :
    readRows l v = read l xs := by
  let ys := read l xs
  have tab : Edge.TableAt v (base v) ys.get :=
    (PeelRAM.words_iff ys v (base v)).mp (h.typed w).1
  have len : (v 168).toNat = ys.length := by rw [h.count,Int.toNat_natCast]; exact (List.length_map _).symm
  unfold readRows
  rw [len]
  have eq : (fun i : Fin ys.length => fun j : Fin l =>
      v (base v + i.val*l + j.val)) = ys.get := funext fun i => funext fun j => tab i j
  rw [eq,List.ofFn_get]

#print axioms Start.schedule
#print axioms Start.law
#print axioms Flat.readback
end CVPRelease.RiseLoop
