import ExactCVP.ReleaseWalkStateBounds

/-!
# The resident cursor and the vote interface

The immutable descriptor and the eleven control words have separate
predicates. Neither constrains the vote scratch, the previous output
registers, or any unmentioned part of memory.
-/

namespace CVPRelease.WalkState

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVPRelease.Flow (Exit)

variable {N P h r base dst : ℕ} {s : State} {m u : Memory}

/-- Fixed part of the block request. -/
structure Fixed (m : Memory) (N P base dst h r : ℕ) : Prop where
  dim : m 210 = (N : ℤ)
  side : m 211 = (P : ℤ)
  source : m 212 = (base : ℤ)
  fields : m 213 = (dst : ℤ)
  denom : m 214 = (Nat.pow 2 (h+3) : ℕ)
  multiplier : m 215 = (r : ℤ)

/-- Slot 244 contains the integer test, while 247 contains its index.
Slot 249 has the option encoding `bestWord`. -/
structure State.At (s : State) (h P : ℕ) (m : Memory) : Prop where
  height : m 240 = (h : ℤ)
  level : m 241 = (s.level : ℤ)
  scale : m 242 = (s.scale : ℤ)
  goal : m 243 = (s.goal : ℤ)
  test : m 244 = rhs P s.index
  old : m 245 = (s.old : ℤ)
  child : m 246 = (s.child : ℤ)
  index : m 247 = (s.index : ℤ)
  seen : m 248 = Verdict.word s.seen
  best : m 249 = (bestWord s.best : ℤ)
  phase : m 255 = (s.phase.code : ℤ)

def readBest : ℕ → Option ℕ
  | 0 => none
  | v+1 => some v

def readPhase : ℕ → Phase
  | 0 => .ask
  | 1 => .abort
  | _ => .finish

/-- Decode only the independent control fields. The height stays fixed,
and the current test is already materialized in the request. -/
def State.read (m : ℕ → ℤ) : State :=
  ⟨(m 241).toNat, (m 242).toNat, (m 245).toNat, (m 243).toNat,
   (m 246).toNat, (m 247).toNat, decide (m 248 = 1),
   readBest (m 249).toNat, readPhase (m 255).toNat⟩

def reply (m : ℕ → ℤ) : Bool := decide (m 229 = 1)

/-- Pure reference for the vote return, with no external cursor argument. -/
def dispatch (m : ℕ → ℤ) : State := (State.read m).step (reply m)

theorem reply_word {b : Bool} (bit : m 229 = Verdict.word b) : reply m = b := by
  rw [reply, bit]
  cases b <;> rfl

theorem State.At.read (a : s.At h P m) : State.read m = s := by
  have best : readBest (bestWord s.best) = s.best := by cases s.best <;> rfl
  have phase : readPhase s.phase.code = s.phase := by cases s.phase <;> rfl
  have seen : decide (m 248 = 1) = s.seen := by rw [a.seen]; cases s.seen <;> rfl
  simp only [State.read, a.level, a.scale, a.old, a.goal, a.child, a.index, seen, a.best,
    a.phase, Int.toNat_natCast, best, phase]

theorem State.At.unique {t : State} (a : s.At h P m) (b : t.At h P m) : s = t :=
  a.read.symm.trans b.read

theorem State.At.dispatch (a : s.At h P m) {b : Bool} (bit : m 229 = Verdict.word b) :
    WalkState.dispatch m = s.step b := by
  rw [WalkState.dispatch, a.read, reply_word bit]

theorem State.At.request (a : s.At h P m) (hs : State.Valid h s)
    (params : Fixed m N P base dst h r) :
    BlockABI.Request m N P base dst (Nat.pow 2 (h+3)) r s.level s.goal (rhs P s.index) := by
  refine ⟨params.dim, params.side, params.source, params.fields, params.denom, params.multiplier,
    ?_, a.goal, a.test⟩
  rw [a.scale, hs.scale, Nat.cast_pow]
  rfl

/-- The frame for a completed vote excludes every descriptor word. -/
theorem Fixed.frame (a : Fixed m N P base dst h r) (fr : SameOutside Repeat.scratch m u) :
    Fixed u N P base dst h r := by
  have keep (i : ℕ) (hi : i ≤ 215) : u i = m i := fr i (by rw [Repeat.mem_scratch]; omega)
  exact ⟨(keep 210 (by decide)).trans a.dim, (keep 211 (by decide)).trans a.side,
    (keep 212 (by decide)).trans a.source, (keep 213 (by decide)).trans a.fields,
    (keep 214 (by decide)).trans a.denom, (keep 215 (by decide)).trans a.multiplier⟩

theorem State.At.frame (a : s.At h P m) (fr : SameOutside Repeat.scratch m u) :
    s.At h P u := by
  have keep (i : ℕ) (hi : 240 ≤ i) : u i = m i := fr i (by rw [Repeat.mem_scratch]; omega)
  exact ⟨(keep 240 (by decide)).trans a.height, (keep 241 (by decide)).trans a.level,
    (keep 242 (by decide)).trans a.scale, (keep 243 (by decide)).trans a.goal,
    (keep 244 (by decide)).trans a.test, (keep 245 (by decide)).trans a.old,
    (keep 246 (by decide)).trans a.child, (keep 247 (by decide)).trans a.index,
    (keep 248 (by decide)).trans a.seen, (keep 249 (by decide)).trans a.best,
    (keep 255 (by decide)).trans a.phase⟩

theorem cast_bits (v : ℕ) : bits (v : ℤ) = v.size := rfl

/-- The width bound on the actual eleven registers. -/
theorem State.At.bits_le (a : s.At h P m) (hs : State.Valid h s) (hp : 2 ≤ P) :
    ∀ i, (240 ≤ i ∧ i ≤ 249) ∨ i = 255 → bits (m i) ≤ width h P := by
  have z := hs.sizes hp
  rintro i (⟨lo, hi⟩ | rfl)
  · interval_cases i
    · rw [a.height]; exact z.height
    · rw [a.level]; exact z.level
    · rw [a.scale]; exact z.scale
    · rw [a.goal]; exact z.goal
    · rw [a.test]; exact z.test
    · rw [a.old]; exact z.old
    · rw [a.child]; exact z.child
    · rw [a.index]; exact z.index
    · rw [a.seen]; exact z.seen
    · rw [a.best]; exact z.best
  · rw [a.phase]; exact z.phase

/-- The only address terms are the caller's two actual pointers. -/
theorem Fixed.bits_le (a : Fixed m N P base dst h r) (fit : N ≤ P)
    (hr : r < P^10 * 2^(h+3)) (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 215) :
    bits (m i) ≤ max (width h P) (max base.size dst.size) := by
  have side : P.size ≤ width h P := by have := side_bits P; unfold width; omega
  interval_cases i
  · rw [a.dim]; exact le_max_of_le_left ((Nat.size_le_size fit).trans side)
  · rw [a.side]; exact le_max_of_le_left side
  · rw [a.source]; exact le_max_of_le_right (le_max_left _ _)
  · rw [a.fields]; exact le_max_of_le_right (le_max_right _ _)
  · rw [a.denom]; exact le_max_of_le_left (denom_bits h P)
  · rw [a.multiplier]; exact le_max_of_le_left (multiplier_bits hr)

variable {hN : 0 < N} {x : Block N} {q : Walk.Query P} {f : Bool → Plan N P}

/-- The actual register chooses the continuation. The repeated guest
restores the cursor and fixed parameters in its return frame. -/
theorem Rep.returned (a : Rep hN x h r s (.call q f))
    {Z : LinftySVP.Algorithm.Program} {F p L T : ℕ} {t : LinftySVP.Algorithm.State}
    {y : Exit Bool} (params : Fixed t.mem N P base dst h r) (cursor : s.At h P t.mem)
    (back : Repeat.End Z F p L T t (Signed.wire q) y) :
    Fixed y.state.mem N P base dst h r ∧ s.At h P y.state.mem ∧
    reply y.state.mem = y.value ∧
    Rep hN x h r (dispatch y.state.mem) (f (Verdict.registerBit y)) := by
  have kept := cursor.frame back.same
  refine ⟨params.frame back.same, kept, reply_word back.bit, ?_⟩
  rw [dispatch, kept.read]
  exact a.call.2.2 (Verdict.registerBit y)

#print axioms State.read
#print axioms reply
#print axioms dispatch
#print axioms State.At.read
#print axioms State.At.request
#print axioms State.At.bits_le
#print axioms Fixed.bits_le
#print axioms Rep.returned

end CVPRelease.WalkState
