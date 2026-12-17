import ExactCVP.ReleaseShotStoreDecode

/-!
# One placed call, including reload and row storage

This entry ends immediately before the caller's continuation. There is
no repetition or back edge here beyond the coordinate loop. The kernel
still distinguishes a rejected reply from an accepted zero vector.
-/

namespace CVPRelease.ShotStore

open Guest (Placed)
open CVPRelease.Flow (Exit Segment)
open Simulation (Mark)
open LinftySVP.Algorithm (Program State run EveryExecution peak_le_initial_plus_twice_elapsed)
open SVPBoost (Reply Ready)
open ShortBits (cap)

def shotCode (S : Program) (pc : ℕ) : Program :=
  Decode.code pc S ++ tailCode (pc+(Decode.code pc S).length)

theorem shot_length (S : Program) (pc : ℕ) :
    (shotCode S pc).length = 134 + 16*S.length := by
  rw [shotCode, List.length_append, tail_length, Decode.code_length]
  omega

theorem shot_placed (pre S post : Program) :
    Placed (pre ++ shotCode S pre.length ++ post) pre.length (shotCode S pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

def shotTicks (n L T : ℕ) := Decode.ticks L T + (1+ticks n)

def shotPrice (F p pc size l n L T : ℕ) : ℕ :=
  SVPBoost.callPrice F p pc size L T + tailPrice F (pc+(115+16*size)) l (cap L / 2) n

theorem price_mono (F pc l n : ℕ) {a b : ℕ} (le : a ≤ b) :
    price F pc l a n ≤ price F pc l b n := by
  unfold price wordBound
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _)

theorem tail_bound {n : ℕ} (F pc l C : ℕ) (r : Reply n) :
    tailPrice F pc l (replyWidth C r) n ≤ tailPrice F pc l (C/2) n := by
  unfold tailPrice
  apply Nat.add_le_add_left
  apply price_mono
  cases r with
  | none => exact Nat.zero_le _
  | some _ => exact le_rfl

variable {P S : Program} {F p out d dest l n T : ℕ} {x : List Bool} {s : State}
  {μ : PMF (Exit (Reply n))} {z : Exit (Reply n)}

/-- The marked guest, its physical observation, and both deterministic
return visits belong to one execution of the same placed host. -/
structure Shot (P S : Program) (F p out d dest l n T : ℕ) (s : State) (x : List Bool)
    (μ : PMF (Exit (Reply n))) : Prop where
  start : Ready F p out d n s x
  physical : Segment P s (shotTicks n x.length T) μ
  law : μ.map Exit.value = Decode.kernel S x T n
  trace : ∃ ν, Decode.Run P S F p out d n s x T ν ∧
    ∀ z ∈ μ.support, ∃ y ∈ ν.support, ∃ u,
      z.value = Decode.reply n (cap x.length) y.value.guest.mem ∧
      z.value = (Decode.readExit n d y).value ∧ z.ticks = y.ticks+(1+ticks n) ∧
      Saved P F p out d dest l x s (Decode.readExit n d y) u z.state

/-- One invocation of a time- and space-bounded guest. There is no
validity, success probability or canonical encoding premise. -/
theorem shot (st : Ready F p out d n s x) (high : 258 ≤ dest) (before : dest+n ≤ p)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l)
    (pl : Placed P s.pc (shotCode S s.pc))
    (bounds : EveryExecution S x (T+1) T T (fun _ => True)) :
    ∃ μ, Shot P S F p out d dest l n T s x μ := by
  classical
  unfold shotCode at pl
  obtain ⟨ν, call⟩ := Decode.total (Address.placed_left pl) st.start bounds
  let obs := ν.map (Decode.readExit n d)
  have all (e : Exit (Reply n)) : ∃ t, e ∈ obs.support →
      ∃ u, Saved P F p out d dest l x s e u t := by
    by_cases he : e ∈ obs.support
    · have here : Placed P e.state.pc (tailCode e.state.pc) := by
        rw [SVPBoost.shot_pc call he]
        exact Address.placed_right pl
      obtain ⟨u, t, a⟩ := after_decode st call he high before left ptr pos here
      exact ⟨t, fun _ => ⟨u, a⟩⟩
    · exact ⟨e.state, fun h => (he h).elim⟩
  choose finish cert using all
  let next (e : Exit (Reply n)) := PMF.pure (Exit.mk e.value (finish e) (1+ticks n))
  have phys (e : Exit (Reply n)) (he : e ∈ obs.support) :
      Segment P e.state (1+ticks n) (next e) := by
    obtain ⟨_, h⟩ := cert e he
    exact h.move.segment e.value
  obtain ⟨path, law⟩ := SVPBoost.step_segment call next PMF.pure phys
    (fun _ _ => by simp only [next, PMF.map, PMF.pure_bind, Function.comp_apply])
  refine ⟨_, st, path, law.trans (PMF.bind_pure _), ν, call, ?_⟩
  intro z hz
  obtain ⟨e, he, hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hq
  obtain ⟨u, saved⟩ := cert e he
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  exact ⟨y, hy, u, call.observed hy, rfl, rfl, saved⟩

namespace Shot

variable (h : Shot P S F p out d dest l n T s x μ)
include h

/-- For a caller that only needs the postcondition at the resume PC. -/
theorem result (hz : z ∈ μ.support) :
    Ready F p out d n z.state x ∧ z.state.pc = s.pc + (shotCode S s.pc).length ∧
    z.state.mem 2 = flag z.value ∧ z.state.mem 125 = ((l-1 : ℕ) : ℤ) ∧
    z.state.mem 126 = ((dest+n : ℕ) : ℤ) ∧ Edge.RowAt z.state.mem dest (z.value.getD 0) ∧
    ∀ a, 258 ≤ a → a < dest → z.state.mem a = s.mem a := by
  obtain ⟨ν, call, trace⟩ := h.trace
  obtain ⟨y, hy, _, _, eq, _, saved⟩ := trace z hz
  have pc : z.state.pc = y.state.pc + 19 := saved.move.next
  rw [eq]
  refine ⟨saved.ready, ?_, saved.store.result.bit, saved.store.result.left, saved.store.result.ptr,
    saved.store.result.row, saved.prior⟩
  rw [pc, (call.valid y hy).next, shot_length]
  omega

theorem cost (hz : z ∈ μ.support) :
    z.state.time ≤ s.time + shotPrice F p s.pc S.length l n x.length T ∧
    z.state.peak ≤ s.peak + 2 * shotPrice F p s.pc S.length l n x.length T := by
  obtain ⟨_, call, trace⟩ := h.trace
  obtain ⟨y, hy, _, _, _, _, saved⟩ := trace z hz
  have before := (call.valid y hy).elapsed
  have after := saved.move.time.trans
    (Nat.add_le_add_left (tail_bound F y.state.pc l (cap x.length) (Decode.readExit n d y).value) _)
  change z.state.time ≤ y.state.time + tailPrice F y.state.pc l (cap x.length / 2) n at after
  rw [(call.valid y hy).next] at after
  have peak := peak_le_initial_plus_twice_elapsed P _ s z.state h.start.well (h.physical.physical z hz)
  rw [shotPrice, SVPBoost.callPrice_eq]
  constructor <;> omega

/-- The distribution can also be read directly from the result buffer. -/
theorem memory_law :
    μ.map (fun z => Edge.rowView z.state.mem dest n) =
      (Decode.kernel S x T n).map (fun r => r.getD 0) := by
  rw [← h.law, PMF.map_comp, PMF.map, PMF.map]
  apply CVPRelease.Flow.bind_on
  intro z hz
  have same : Edge.rowView z.state.mem dest n = z.value.getD 0 :=
    funext (h.result hz).2.2.2.2.2.1
  exact congrArg PMF.pure same

end Shot

end CVPRelease.ShotStore
