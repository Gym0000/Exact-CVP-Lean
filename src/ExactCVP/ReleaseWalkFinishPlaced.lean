import ExactCVP.ReleaseWalkFinishRuns
import ExactCVP.ReleaseWalkFinishCost

/-!
# Execution at a live site

One endpoint witnesses the exact step count, the actual elapsed charge,
the live continuation and the four words specified by the entry memory.
The write prefix protects the descriptor and encoded tables even during
the indirect reads.
-/

namespace CVPRelease.WalkFinish

open WalkState CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- A deterministic breakpoint, priced up to the absolute continuation.
The span can also be used with any larger program address limit. -/
structure Return (H : Program) (h base P : ℕ) (z t : Machine) (k : ℕ) : Prop where
  move : Adaptive.Move H writes (budget h base P z.pc) z t ⟨k, t.time - z.time⟩
  next : t.pc = z.pc + length
  words : (selected z.mem).At t.mem
  written : PrefixIn text z.mem k writes
  span : ∀ L, z.pc + length ≤ L → Span (window h base P) L H z t k

variable {N P base dst h r k : ℕ} {x : Block N} {s : State} {z t : Machine} {H : Program}

/-- No upper bound on the placement, no well-formedness assumption and
no condition on any unmentioned word are needed for this execution. -/
theorem placed (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed z.mem N P base dst h r) (enc : BlockABI.Encoded z.mem base x)
    (a : s.At h P z.mem) (valid : s.Valid h) (stop : s.phase ≠ .ask)
    (live : z.halted = false) (here : At H z.pc (code z.pc)) :
    ∃ t, Return H h base P z t (ticks s.candidate (verify hN x s.candidate)) := by
  obtain ⟨u, path, words⟩ := exact_run hN fit high hx fixed enc a valid stop
  obtain ⟨y, mem, pc, running, spans⟩ := path.steps z rfl
  subst u
  let n := ticks s.candidate (verify hN x s.candidate)
  have span := spans H live here (z.pc+length) le_rfl
  have member : y ∈ (run H n z).support := by rw [span.run, PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H n z y member
  have cost := span.time.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_left _ (ticks_le ..)).trans (price_le high hp h z.pc)) _)
  exact ⟨y, ⟨⟨span.run, running live, (Nat.add_sub_of_le mono).symm, path.writes H z rfl live here⟩,
    ticks_le .., Nat.sub_le_iff_le_add'.mpr cost⟩, pc, words, path.writes, spans H live here⟩

namespace Return

variable (ret : Return H h base P z t k)
include ret

theorem live : t.halted = false := ret.move.path.live

theorem run_eq : run H k z = PMF.pure t := ret.move.path.run_eq

theorem resume (n : ℕ) : run H (k+n) z = run H n t := by
  rw [run_add, ret.run_eq, PMF.pure_bind]

theorem time_le : t.time ≤ z.time + (budget h base P z.pc).time :=
  ret.move.path.time.le.trans (Nat.add_le_add_left ret.move.bound.2 _)

theorem frame : SameOutside writes z.mem t.mem := ret.move.frame

theorem frame_at {j : ℕ} (hj : j ≤ k) {u : Machine} (hu : u ∈ (run H j z).support) :
    SameOutside writes z.mem u.mem :=
  ret.move.path.writes.frame j hj u hu

/-- All high addresses, the immutable parameters, the caller's request
and vote words, and the untouched cursor words survive every prefix. -/
theorem protected_at (high : 256 < base) (fixed : Fixed z.mem N P base dst h r)
    (enc : BlockABI.Encoded z.mem base x)
    {j : ℕ} (hj : j ≤ k) {u : Machine} (hu : u ∈ (run H j z).support) :
    Fixed u.mem N P base dst h r ∧ BlockABI.Encoded u.mem base x ∧
    (∀ i, 26 ≤ i → i ≤ 244 → u.mem i = z.mem i) ∧
    (∀ i, 247 ≤ i → i ≤ 249 → u.mem i = z.mem i) ∧
    u.mem 254 = z.mem 254 ∧ u.mem 255 = z.mem 255 ∧ ∀ i > 256, u.mem i = z.mem i := by
  have fr := ret.frame_at hj hu
  refine ⟨keep_fixed fixed fr, keep_encoded high enc fr, fun i _ _ => fr i ?_,
    fun i _ _ => fr i ?_, fr 254 ?_, fr 255 ?_, fun i _ => fr i ?_⟩ <;>
    rw [mem_writes] <;> omega

theorem peak (well : WellFormed z) :
    WellFormed t ∧ t.peak ≤ z.peak + 2 * (budget h base P z.pc).time := by
  have member : t ∈ (run H k z).support := by rw [ret.run_eq, PMF.mem_support_pure_iff]
  have le := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H k z t well member
  exact ⟨ret.move.well well,
    le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ret.move.bound.2) _)⟩

theorem move_into {E : Finset ℕ} {cap : Adaptive.Charge} (allow : writes ⊆ E)
    (cost : (budget h base P z.pc).fits cap) :
    Adaptive.Move H E cap z t ⟨k, t.time - z.time⟩ :=
  ⟨ret.move.path.enlarge allow, ret.move.bound.1.trans cost.1, ret.move.bound.2.trans cost.2⟩

theorem result (hN : 0 < N) (fixed : Fixed z.mem N P base dst h r)
    (enc : BlockABI.Encoded z.mem base x) (a : s.At h P z.mem) :
    (ResultWords.encode (verify hN x s.candidate)).At t.mem ∧
    BlockABI.Result t.mem (verify hN x s.candidate) ∧
    BlockABI.observe N t.mem = verify hN x s.candidate := by
  have words := ret.words
  rw [selected_eq hN a fixed enc] at words
  have result := ResultWords.result words
  exact ⟨words, result, BlockABI.observe_result _ result⟩

theorem failure (empty : selected z.mem = ResultWords.empty) :
    t.mem 250 = 0 ∧ t.mem 251 = 0 ∧ t.mem 252 = 0 ∧ t.mem 253 = 0 := by
  have words := ret.words
  rw [empty] at words
  exact ⟨words.status, words.first, words.second, words.third⟩

end Return

/-- In a concrete concatenation the first instruction of the suffix is
still pending and receives exactly the remaining fuel. -/
theorem embedded (before after : Program) (pc : z.pc = before.length)
    (hN : 0 < N) (fit : N ≤ P) (hp : 2 ≤ P) (high : 256 < base) (hx : Fits x h)
    (fixed : Fixed z.mem N P base dst h r) (enc : BlockABI.Encoded z.mem base x)
    (a : s.At h P z.mem) (valid : s.Valid h) (stop : s.phase ≠ .ask)
    (live : z.halted = false) :
    let H := before ++ code before.length ++ after
    let n := ticks s.candidate (verify hN x s.candidate)
    ∃ t, Return H h base P z t n ∧ H[t.pc]? = after[0]? ∧ ∀ l, run H (n+l) z = run H l t := by
  intro H n
  have here : At H z.pc (code z.pc) := by rw [pc]; exact placed_code before after
  obtain ⟨t, ret⟩ := placed hN fit hp high hx fixed enc a valid stop live here
  refine ⟨t, ret, ?_, ret.resume⟩
  rw [ret.next, pc, ← code_length before.length, ← List.length_append]
  unfold H
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]

#print axioms placed
#print axioms Return.live
#print axioms Return.run_eq
#print axioms Return.resume
#print axioms Return.time_le
#print axioms Return.frame
#print axioms Return.frame_at
#print axioms Return.protected_at
#print axioms Return.peak
#print axioms Return.move_into
#print axioms Return.result
#print axioms Return.failure
#print axioms embedded

end CVPRelease.WalkFinish
