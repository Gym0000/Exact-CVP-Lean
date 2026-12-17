import ExactCVP.ReleaseShotStoreABI

/-!
# From a supported decode exit to a resident result row

The two shot registers and the earlier rows are taken from the state before
the call. Their survival through decode and reload follows from the existing
physical frames. Only accepted observations use the decoder's word witnesses.
-/

namespace CVPRelease.ShotStore

open CVPRelease.Flow (Exit)
open Simulation (Mark)
open Guest (Placed)
open LinftySVP.Algorithm (Program State run run_add)
open SVPBoost (Reply Ready reloadCode reloadOps observed_words)
open ShortBits (cap)

variable {P S : Program} {s u t : State} {x : List Bool}
  {F p out d dest n l T : ℕ} {ν : PMF (Exit Mark)} {e : Exit (Reply n)}

/-- Cap in magnitude bits. Rejection pays for no payload bits. -/
def replyWidth (C : ℕ) : Reply n → ℕ
  | none => 0
  | some _ => C / 2

/-- The one-instruction pointer reload and the returning store, relocated
together at the decoder's actual successor PC. -/
def tailCode (pc : ℕ) : Program := reloadCode pc ++ code (pc+1)

theorem tail_length (pc : ℕ) : (tailCode pc).length = 19 := by
  rw [tailCode, List.length_append, code_length]
  rfl

def tailPrice (F pc l w n : ℕ) : ℕ :=
  SVPBoost.blockPrice F (pc+1) + price F (pc+1) l w n

abbrev Reload (P : Program) (F : ℕ) (e : Exit (Reply n)) (u : State) :=
  Parse.Visit (Parse.window F 0) reloadOps {228} P e.state u

theorem observation (call : Decode.Run P S F p out d n s x T ν)
    (he : e ∈ (ν.map (Decode.readExit n d)).support) :
    Reading d e.value e.state.mem ∧ Fits (replyWidth (cap x.length) e.value) e.value := by
  cases eq : e.value with
  | none =>
    have no : e.state.mem 2 = 0 := by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
      exact (call.reject_iff hy).mpr ((call.observed hy).symm.trans eq)
    exact ⟨⟨no, fun _ h => by cases h⟩, fits_none n 0⟩
  | some z =>
    have obs := observed_words call he eq
    refine ⟨⟨obs.ok, ?_⟩, ?_⟩
    · intro y ey
      obtain rfl := Option.some.inj ey
      exact fun i => (obs.cells i).1
    · intro i
      change LinftySVP.Algorithm.bits (z i) ≤ cap x.length / 2
      have := SVPBoost.coordinate_width obs.words i
      omega

/-- The call does not change either loop register or any older output
word between the low registers and the beginning of the query. -/
theorem reload_frame (st : Ready F p out d n s x) (call : Decode.Run P S F p out d n s x T ν)
    (he : e ∈ (ν.map (Decode.readExit n d)).support) (visit : Reload P F e u)
    (a : ℕ) (ha : a = 125 ∨ a = 126 ∨ (258 ≤ a ∧ a < p)) : u.mem a = s.mem a := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  have low := st.aboveControl
  have fit := st.fits
  have above := st.above
  have sep := st.sep
  exact (visit.frame _ (by simp; omega)).trans ((call.valid y hy).frame a (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- The interface for a caller that already has the result of reload_visit. -/
theorem entry_of_reload (st : Ready F p out d n s x)
    (call : Decode.Run P S F p out d n s x T ν)
    (he : e ∈ (ν.map (Decode.readExit n d)).support)
    (visit : Reload P F e u) (restored : Ready F p out d n u x)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l) :
    Entry d dest l e.value u.mem ∧ Fits (replyWidth (cap x.length) e.value) e.value := by
  obtain ⟨read, width⟩ := observation call he
  have keep := reload_frame st call he visit
  have := st.aboveControl
  have := st.above
  have := st.sep
  exact ⟨⟨⟨(visit.frame _ (by simp)).trans read.bit,
    fun z eq i => (visit.frame _ (by simp; omega)).trans (read.cells z eq i)⟩,
    restored.expected, restored.dst, (keep _ (.inl rfl)).trans left,
    (keep _ (.inr (.inl rfl))).trans ptr, pos⟩, width⟩

/-- The same exit, reload state, and storage state witness all conclusions. -/
structure Saved (P : Program) (F p out d dest l : ℕ) (x : List Bool)
    (s : State) (e : Exit (Reply n)) (u t : State) : Prop where
  reload : Reload P F e u
  restored : Ready F p out d n u x
  store : Returned P F d dest l (replyWidth (cap x.length) e.value) e.value u t
  ready : Ready F p out d n t x
  prior : ∀ a, 258 ≤ a → a < dest → t.mem a = s.mem a
  move : Adaptive.Move P e.state t (e.state.pc+19) (1+ticks n)
    (tailPrice F e.state.pc l (replyWidth (cap x.length) e.value) n)
  reachable : t ∈ (run P (e.ticks+(1+ticks n)) s).support

theorem after_decode (st : Ready F p out d n s x)
    (call : Decode.Run P S F p out d n s x T ν)
    (he : e ∈ (ν.map (Decode.readExit n d)).support)
    (high : 258 ≤ dest) (before : dest+n ≤ p)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l)
    (pl : Placed P e.state.pc (tailCode e.state.pc)) :
    ∃ u t, Saved P F p out d dest l x s e u t := by
  unfold tailCode at pl
  obtain ⟨u, visit, restored⟩ := SVPBoost.reload_visit st call he (Address.placed_left pl)
  have pc : u.pc = e.state.pc + 1 := visit.pc
  have here : Placed P u.pc (code u.pc) := by rw [pc]; exact Address.placed_right pl
  obtain ⟨h, fit⟩ := entry_of_reload st call he visit restored left ptr pos
  obtain ⟨t, store⟩ := placed_run (layout_of_start st.start high before) h fit restored.live here
  have live : e.state.halted = false := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact (call.valid y hy).live
  have reloadMove : Adaptive.Move P e.state u (e.state.pc+1) 1
      (SVPBoost.blockPrice F (e.state.pc+1)) := by
    refine ⟨live, visit.span.run, pc, visit.live, ?_⟩
    have time : u.time ≤ e.state.time + (Parse.window F 0).unit (e.state.pc+1) * 1 :=
      visit.span.time
    rw [SVPBoost.blockPrice_eq]
    simpa only [mul_one] using time
  have move := reloadMove.trans store.move
  rw [pc] at move
  refine ⟨u, t, visit, restored, store, store.ready restored before, ?_, move, ?_⟩
  · intro a ha prev
    exact (store.previous a ha prev).trans (reload_frame st call he visit a (by omega))
  · rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨e.state, call.asSegment.1.physical e he, move.reachable⟩

namespace Saved

variable (h : Saved P F p out d dest l x s e u t)
include h

theorem result :
    (∀ i : Fin n, t.mem (dest+i.val) = e.value.getD 0 i) ∧
    t.mem 126 = ((dest+n : ℕ) : ℤ) ∧ t.mem 125 = ((l-1 : ℕ) : ℤ) ∧
    t.mem 2 = flag e.value ∧ Guest.Clean F t.mem :=
  ⟨h.store.result.row, h.store.result.ptr, h.store.result.left, h.store.result.bit, h.ready.clean⟩

theorem prior_rows {base rows : ℕ} (high : 258 ≤ base) (before : base+rows*n ≤ dest)
    (j : Fin rows) (i : Fin n) : t.mem (base+j.val*n+i.val) = s.mem (base+j.val*n+i.val) := by
  have := Edge.row_end j n
  apply h.prior <;> omega

theorem rejected (bad : e.value = none) :
    NoLoad P u (ticks n) ∧ t.mem 2 = 0 ∧ ∀ i : Fin n, t.mem (dest+i.val) = 0 := by
  have row := h.store.result.row
  have flagEq := h.store.result.bit
  rw [bad] at row flagEq
  exact ⟨h.store.no_load bad, flagEq, row⟩

theorem accepted {z : Spec.Coeff n} (yes : e.value = some z) :
    t.mem 2 = 1 ∧ Edge.RowAt t.mem dest z ∧ Edge.RowAt t.mem d z ∧
    ∀ i : Fin n, ∀ v ∈ (run P (loadTick i.val) u).support,
      P[v.pc]? = some (.load 23 22) ∧ v.mem (d+i.val) = z i := by
  have row := h.store.result.row
  have flagEq := h.store.result.bit
  rw [yes] at row flagEq
  exact ⟨flagEq, row, h.store.result.cells z yes, fun i v hv =>
    ⟨(h.store.load_at yes i hv).2.1, (h.store.load_at yes i hv).2.2.2.1⟩⟩

end Saved

end CVPRelease.ShotStore
