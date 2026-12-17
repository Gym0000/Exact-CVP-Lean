import ExactCVP.ReleaseSpineRiseParent

/-! # One step on a prefix of the actual chain -/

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

open LevelReuse (Cache)
open WindowStep (inputBits)
open NextNorm (pack)

structure Schedule (sq : Fin n → ℚ) (p : Fraction) (fs : List (Frame n)) (b : ℕ) : Prop where
  rank : 0 < n
  trace : Spine.Trace sq n fs
  first : fs.head? = some (Spine.call sq 0 ((p.num : ℚ) / p.den) n)
  length : fs.length ≤ n+1
  fields : ∀ j (hj : j < fs.length), Fits b (actual p j fs[j])

/-- A trace and bounds on the original data suffice. The initial pair need
not be canonical. The field bound includes all later canonical inputs. -/
theorem schedule (C : Cache n) (hn : 0 < n) (val : (p.num : ℚ) / p.den = s)
    (tr : Spine.Trace sq n (plan sq s n))
    (lengths : ∀ r, Spine.Fits (3*inputBits C p) (sq r)) :
    Schedule sq p (plan sq s n) (SpineRAM.fieldBound n (inputBits C p)) := by
  have head := Spine.head_plan sq s n
  have pos : 0 < s := (tr.context _ (List.mem_of_mem_head? (show _ ∈ _ from head))).positive
  have len := (Spine.length_plan sq s n).2
  refine ⟨hn, tr, by rw [val]; exact head, len, ?_⟩
  intro k hk
  have bound := SpineRAM.fields_le C p
  rw [SpineRAM.width_eq] at bound
  rw [actual]
  split
  · have raw : bits p.num ≤ inputBits C p ∧ bits p.den ≤ inputBits C p := by
      unfold inputBits; omega
    exact ⟨by omega, by omega⟩
  · have small := Spine.variance_bits_at tr lengths (NextNorm.seed_variance C pos val) k hk
    have le := Nat.mul_le_mul_right (Spine.growth n) (show k ≤ n by omega)
    obtain ⟨num,den⟩ := NextNorm.fits_iff.mp (small.mono (le_trans (by omega) bound))
    exact ⟨num, den⟩

theorem Schedule.head (h : Schedule sq p fs b) (hz : 0 < fs.length) :
    fs[0] = Spine.call sq 0 ((p.num : ℚ) / p.den) n := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hz, ← List.head?_eq_getElem?, h.first]

theorem Schedule.value (h : Schedule sq p fs b) (hj : j < fs.length) :
    let q := actual p j fs[j]
    (q.num : ℚ) / q.den = fs[j].variance := by
  cases j with
  | zero => rw [h.head hj]; rfl
  | succ j => exact NextNorm.fraction_value _

theorem Schedule.ctx (h : Schedule sq p fs b) (hj : j < fs.length) :
    Spine.Context sq n fs[j] := h.trace.context _ (List.getElem_mem hj)

theorem Schedule.index (h : Schedule sq p fs b) (hj : j < fs.length) :
    0 < fs[j].result.index ∧ fs[j].result.index ≤ Pick.count n := by
  rw [(h.ctx hj).computed]
  have hidx := Pick.choose_min (fs[j].data sq) fs[j].variance h.rank
  exact ⟨hidx.1,hidx.2.1⟩

/-- All higher rows can stay resident. Only the two cursor words change
between successive entries, apart from the disposable registers. -/
structure Ready (d : ℕ) (p : Fraction) (fs : List (Frame n)) (k : ℕ) (u : Memory) : Prop
    extends Cursor d n k u where
  rows : Stored u d p fs

theorem ready_of_output {a : ℕ} {C : Cache n} (out : SpineRAM.Output a d sq s C p u) :
    Ready d p (plan sq s n) (plan sq s n).length u :=
  ⟨⟨out.rank,out.cursor,out.count⟩,out.rows⟩

theorem Ready.control (h : Ready d p fs j u) (high : 257 ≤ d) :
    Ready d p fs j (u.update ctl 1) := by
  have fr := (SameOutside.refl writes u).update (show ctl ∈ writes by decide) 1
  refine ⟨⟨?_,?_,?_⟩,keep_rows high h.rows fr⟩ <;>
    simp [Finsupp.update_apply,show ctl = 256 from rfl,h.rank,h.ptr,h.count]

def indexAt : List (Frame n) → ℕ → ℕ
  | [], _ => 0
  | f::_, 0 => f.result.index
  | _::rest, i+1 => indexAt rest i

theorem indexAt_eq (hi : i < fs.length) : indexAt fs i = fs[i].result.index := by
  induction fs generalizing i with
  | nil => simp at hi
  | cons f fs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

def optTicks (fs : List (Frame n)) (j : ℕ) :=
  if j = 0 then 6 else 1 + parentTicks n (indexAt fs (j-1))
def ticks (fs : List (Frame n)) (j : ℕ) := 25 + optTicks fs j

theorem optTicks_succ (hi : i < fs.length) :
    optTicks fs (i+1) = 1 + parentTicks n fs[i].result.index := by
  simp [optTicks, indexAt_eq hi]

def lower (d j : ℕ) := if j = 0 then d else top d (j-1)+1
def upper (d j : ℕ) := if j = 0 then d else top d (j-1)+4

/-- The two alternatives refer to the ordinal, never to the cut or offset. -/
structure Choice (p : Fraction) (fs : List (Frame n)) (j : ℕ) (v : Memory) : Prop where
  original : j = 0 → Original v
  emit : ∀ i, i+1 = j → ∀ hi : i < fs.length,
    Scaled (actual p i fs[i]) n fs[i].result.index v

structure Result (d : ℕ) (p : Fraction) (fs : List (Frame n)) (j : ℕ)
    (hj : j < fs.length) (v : Memory) : Prop where
  loaded : Loaded d j fs[j] (actual p j fs[j]) v
  choice : Choice p fs j v
  rows : Stored v d p fs

theorem Result.ready {hj : j < fs.length} (r : Result d p fs j hj v) :
    Ready d p fs j v := ⟨r.loaded.toCursor,r.rows⟩

/-- The intermediate memory is the one at the real branch, after 25 steps. -/
structure Step (W : Window) (d : ℕ) (p : Fraction) (fs : List (Frame n))
    (j : ℕ) (hj : j < fs.length) (u v : Memory) : Prop where
  ready : Ready d p fs (j+1) u
  split : ∃ w, Path W (top d j) (top d (j+1)) writes current u w 25 ∧
    Loaded d j fs[j] (actual p j fs[j]) w ∧
    Path W (lower d j) (upper d j) armWrites opt w v (optTicks fs j)
  result : Result d p fs j hj v

variable {hj : j < fs.length}

theorem Step.path (h : Step W d p fs j hj u v) :
    Path W (lower d j) (top d (j+1)) writes text u v (ticks fs j) := by
  obtain ⟨_, first, _, last⟩ := h.split
  refine (first.widen ?_ le_rfl).seq ((last.mono arm_sub).widen le_rfl ?_)
  · unfold lower top; split <;> omega
  · unfold upper top; split <;> omega

theorem Step.runs (h : Step W d p fs j hj u v) :
    Runs W text u (ticks fs j) writes (Result d p fs j hj) :=
  ⟨v, _, h.path.steps, le_rfl, h.result, h.path.frame, h.path.writes⟩

theorem step (h : Schedule sq p fs b) (high : 257 ≤ d)
    (hj : j < fs.length) (rd : Ready d p fs (j+1) u) :
    ∃ v, Step (window d n b) d p fs j hj u v := by
  have cap := room d n b
  have limit : top d (j+1) ≤ (window d n b).hi := by
    apply le_trans _ (le_max_right 257 (top d (n+1)))
    have := h.length
    unfold top; omega
  obtain ⟨w, pop, loaded, primed⟩ := current_path cap high limit rd.toCursor
    (rd.rows j hj) (h.ctx hj).bounded (h.index hj).2 (h.fields j hj)
  have rows := keep_rows high rd.rows pop.frame
  have branch : Exec (window d n b) (lower d j) (upper d j) armWrites opt w
      (optTicks fs j) (Choice p fs j) := by
    cases j with
    | zero =>
      obtain ⟨v, path, out⟩ := opt_zero (lo := d) (hi := d) cap primed
      exact ⟨v, path, fun _ => out, fun i e => (Nat.succ_ne_zero i e).elim⟩
    | succ i =>
      have lt : i < fs.length := by omega
      rw [optTicks_succ lt]
      have lim : top d (i+1) ≤ (window d n b).hi := by rw [SpineRAM.top_succ] at limit; omega
      obtain ⟨v, path, out⟩ := opt_succ cap h.rank high lim primed
        (rows i lt) (h.fields i lt) (h.index lt).2
      refine ⟨v, path, fun e => (Nat.succ_ne_zero i e).elim, ?_⟩
      intro k eq _
      obtain rfl := Nat.succ.inj eq
      exact out
  obtain ⟨v,last,out⟩ := branch
  exact ⟨v,rd,⟨w,pop,loaded,last⟩,loaded.keep last.frame,out,
    keep_rows high rows (last.frame.mono arm_sub)⟩

#print axioms indexAt
#print axioms ticks
#print axioms schedule
#print axioms step
#print axioms Step.runs

end CVPRelease.SpineRise
