import ExactCVP.ReleaseSVPBoostPrice

/-!
# Repeated calls in one host

The finite code builder relocates each copy of the same decoder. A call
returns to a one-instruction reload, then the next copy uses the same
resident input, output, dirty destination and guest bank. A snapshot is
a mathematical observation at that return, before the array is reused.
-/

namespace CVPRelease.SVPBoost

open Guest CVPRelease.Flow Simulation
open Spec (Basis svpBits)
open LinftySVP.Algorithm (Program State run peak_le_initial_plus_twice_elapsed)

abbrev Shots (n : ℕ) := List (Exit (Reply n))

/-- Chronological observations of the returned flag and integer array. -/
noncomputable def replies {n : ℕ} (w : Exit (Shots n)) : Tape n := w.value.map Exit.value

/-- Relocated, straight-line repetition. The solver may itself branch
randomly and take different numbers of steps on different paths. -/
def body (S : Program) : ℕ → ℕ → Program
  | 0, _ => []
  | k+1, pc =>
    let after := pc + (Decode.code pc S).length
    Decode.code pc S ++ (reloadCode after ++ body S k (after+1))

def code (S : Program) (k pc : ℕ) : Program := saveCode pc ++ body S k (pc+2)

theorem body_length (S : Program) (k pc : ℕ) :
    (body S k pc).length = k * (116 + 16 * S.length) := by
  induction k generalizing pc with
  | zero => simp [body]
  | succ k ih =>
    simp only [body, List.length_append, reload_code, List.length_cons, List.length_nil, ih,
      Decode.code_length, Nat.succ_mul]
    omega

theorem code_length (S : Program) (k pc : ℕ) :
    (code S k pc).length = 2 + k * (116 + 16 * S.length) := by
  rw [code, List.length_append, body_length]
  rfl

theorem placed_code (pre S post : Program) (k : ℕ) :
    Placed (pre ++ code S k pre.length ++ post) pre.length (code S k pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- One actual sequence of return snapshots and reload visits, retaining
their intermediate states, durations and complete decoder certificates. -/
inductive Chain (H S : Program) (F p out d n : ℕ) (x : List Bool) (T : ℕ) :
    State → ℕ → Shots n → State → ℕ → Prop where
  | nil (s : State) (ready : Ready F p out d n s x) : Chain H S F p out d n x T s 0 [] s 0
  | cons {s t u : State} {k j : ℕ} {es : Shots n} {ν : PMF (Exit Mark)} {e : Exit (Reply n)}
      (ready : Ready F p out d n s x) (placed : Placed H s.pc (Decode.code s.pc S))
      (call : Decode.Run H S F p out d n s x T ν)
      (sample : e ∈ (ν.map (Decode.readExit n d)).support)
      (again : Parse.Visit (Parse.window F 0) reloadOps {228} H e.state t)
      (tail : Chain H S F p out d n x T t k es u j) :
      Chain H S F p out d n x T s (k+1) (e :: es) u (e.ticks + (1+j))

variable {H S : Program} {F p out d m n T k j : ℕ} {s t : State} {x : List Bool}
  {Q : Basis m n} {es : Shots n} {ν : PMF (Exit Mark)} {e : Exit (Reply n)}

theorem shot_pc (r : Decode.Run H S F p out d n s x T ν)
    (he : e ∈ (ν.map (Decode.readExit n d)).support) :
    e.state.pc = s.pc + (Decode.code s.pc S).length := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  exact (r.successor hy).1

theorem Chain.final_ready (h : Chain H S F p out d n x T s k es t j) : Ready F p out d n t x := by
  induction h with
  | nil _ r => exact r
  | cons _ _ _ _ _ _ ih => exact ih

theorem Chain.length (h : Chain H S F p out d n x T s k es t j) : es.length = k := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Chain.next (h : Chain H S F p out d n x T s k es t j) :
    t.pc = s.pc + k * (116 + 16 * S.length) := by
  induction h with
  | nil => simp
  | @cons s t u k j es ν e _ _ r he again _ ih =>
    have pc := shot_pc r he
    rw [Decode.code_length] at pc
    have one : t.pc = e.state.pc + 1 := again.pc
    rw [Nat.succ_mul]
    omega

/-- Actual charged decoder prices and the structured reload price at
each call's own PC, independent of which reply is returned. -/
def bodyPrice (F p size l T : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, pc =>
    let next := pc + (115 + 16 * size) + 1
    callPrice F p pc size l T + blockPrice F next +
      bodyPrice F p size l T k next

def price (F p pc size l T k : ℕ) :=
  blockPrice F (pc+2) * 2 + bodyPrice F p size l T k (pc+2)

theorem Chain.time (h : Chain H S F p out d n x T s k es t j) :
    t.time ≤ s.time + bodyPrice F p S.length x.length T k s.pc := by
  induction h with
  | nil => simp [bodyPrice]
  | @cons s t u k j es ν e _ _ r he again _ ih =>
    have pc := shot_pc r he
    rw [Decode.code_length] at pc
    have next : t.pc = e.state.pc + 1 := again.pc
    have reload : t.time ≤ e.state.time + (Parse.window F 0).unit (e.state.pc + 1) * 1 :=
      again.span.time
    have elapsed : e.state.time ≤ s.time + Decode.price F p s.pc S.length x.length T := by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
      exact (r.valid y hy).elapsed
    rw [next, pc] at ih
    rw [pc, mul_one] at reload
    rw [bodyPrice, callPrice_eq, blockPrice_eq]
    omega

/-- A snapshot is always a supported physical exit of the corresponding
decoder invocation. The call entry can depend on earlier replies. -/
theorem Chain.member (h : Chain H S F p out d n x T s k es t j) (mem : e ∈ es) :
    ∃ a : State, ∃ μ, Decode.Run H S F p out d n a x T μ ∧
      e ∈ (μ.map (Decode.readExit n d)).support := by
  induction h with
  | nil => simp at mem
  | cons _ _ r he _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, _, r, he⟩
    · exact ih later

theorem Chain.observed (h : Chain H S F p out d n x T s k es t j) (mem : e ∈ es) :
    e.value = readWords n d e.state.mem := by
  obtain ⟨_, _, _, he⟩ := h.member mem
  obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  rfl

/-- A composable law with the entire list of return states attached. -/
structure Batch (H S : Program) (F p out d : ℕ) (Q : Basis m n) (T k : ℕ) (s : State)
    (μ : PMF (Exit (Shots n))) : Prop where
  physical : Segment H s (k * (Decode.ticks (svpBits Q).length T + 1)) μ
  law : μ.map replies = tapes S Q T k
  trace : ∀ w ∈ μ.support, Chain H S F p out d n (svpBits Q) T s k w.value w.state w.ticks

private noncomputable def attach (e : Exit (Reply n)) (w : Exit (Shots n)) : Exit (Shots n) :=
  ⟨e :: w.value, w.state, 1 + w.ticks⟩

private theorem attach_segment {μ : PMF (Exit (Shots n))} {B : ℕ}
    (a : Parse.Visit (Parse.window F 0) reloadOps {228} H e.state t)
    (h : Segment H t B μ) : Segment H e.state (1+B) (μ.map (attach e)) := by
  have pre := h.prepend (show run H 1 e.state = PMF.pure t from a.span.run)
  have add := pre.map (List.cons e)
  rw [PMF.map_comp] at add
  exact add

theorem batch_total (pl : Placed H s.pc (body S k s.pc))
    (st : Ready F p out d n s (svpBits Q))
    (bounds : LinftySVP.Algorithm.EveryExecution S (svpBits Q) (T+1) T T (fun _ => True)) :
    ∃ μ, Batch H S F p out d Q T k s μ := by
  classical
  induction k generalizing s with
  | zero =>
    refine ⟨PMF.pure ⟨[], s, 0⟩, ?_, ?_, ?_⟩
    · rw [zero_mul]; exact Flow.at_entry _ _ _
    · rw [tapes_zero, PMF.map, PMF.pure_bind]; rfl
    · intro w hw
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hw
      exact .nil s st
  | succ k ih =>
    rw [body] at pl
    have placed := Address.placed_left pl
    have rest := Address.placed_right pl
    obtain ⟨ν, r⟩ := Decode.total placed st.start bounds
    let μ := ν.map (Decode.readExit n d)
    let B := k * (Decode.ticks (svpBits Q).length T + 1)
    have cont (e : Exit (Reply n)) : ∃ ξ : PMF (Exit (Shots n)), e ∈ μ.support →
        Segment H e.state (1+B) ξ ∧
        ξ.map replies = (tapes S Q T k).map (List.cons e.value) ∧
        ∀ w ∈ ξ.support, Chain H S F p out d n (svpBits Q) T s (k+1) w.value
          w.state (e.ticks + w.ticks) := by
      by_cases he : e ∈ μ.support
      · have pc := shot_pc r he
        have reload : Placed H e.state.pc (reloadCode e.state.pc) := by
          rw [pc]; exact Address.placed_left rest
        obtain ⟨t, a, ready⟩ := reload_visit st r he reload
        have later : Placed H t.pc (body S k t.pc) := by
          rw [show t.pc = e.state.pc + 1 from a.pc, pc]
          exact Address.placed_right rest
        obtain ⟨η, b⟩ := ih later ready
        refine ⟨η.map (attach e), fun _ => ⟨attach_segment a b.physical, ?_, ?_⟩⟩
        · rw [← b.law, PMF.map_comp, PMF.map_comp]
          rfl
        · intro w hw
          obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
          exact .cons st placed r he a (b.trace v hv)
      · exact ⟨PMF.pure ⟨[], e.state, 0⟩, fun h => (he h).elim⟩
    choose next h using cont
    obtain ⟨seg, law⟩ := r.asSegment
    refine ⟨Flow.sequence μ next, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul, Nat.add_comm, Nat.add_assoc]
      exact seg.seq (fun e he => (h e he).1)
    · rw [Flow.sequence, PMF.map_bind, tapes_succ, ← law]
      conv => rhs; rw [PMF.bind_map]
      apply Flow.bind_on
      intro e he
      rw [PMF.map_comp]
      exact (h e he).2.1
    · intro w hw
      obtain ⟨e, he, hw⟩ := (PMF.mem_support_bind_iff ..).mp hw
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
      exact (h e he).2.2 v hv

theorem batch (pl : Placed H s.pc (body S k s.pc))
    (st : Ready F p out d n s (svpBits Q)) (sol : Trial S Q T) :
    ∃ μ, Batch H S F p out d Q T k s μ := batch_total pl st sol.1

#print axioms body_length
#print axioms code_length
#print axioms placed_code
#print axioms shot_pc
#print axioms Chain.final_ready
#print axioms Chain.length
#print axioms Chain.member
#print axioms Chain.observed
#print axioms attach_segment
#print axioms batch_total
#print axioms body
#print axioms code
#print axioms bodyPrice
#print axioms price
#print axioms Decode.ticks
#print axioms Chain.next
#print axioms Chain.time
#print axioms batch

end CVPRelease.SVPBoost
