import ExactCVP.ReleaseShotStoreFixture

/-! # Boundary executions in the real machine -/

namespace CVPRelease.ShotStore.Boundary

open LinftySVP.Algorithm (run)
open CVPBase.Encoding (Signed Truncated)
open Decode.Boundary (tagged stored small redundant)
open ShortBits (cap)

def broken := tagged [true, true, false, true, true, false]

/-- One negative word is fully written by the decoder. The second sign
is missing. The second source cell still contains completely arbitrary
dirt. The last shot writes two actual zeros without executing any load. -/
theorem partial_rejection (dirty : ℕ → ℤ) :
    ∃ y u t, Case small broken 1 dirty y u t ∧
      y.state.mem 11 = 1 ∧ y.state.mem 9 = 0 ∧
      u.mem (dst small) = -1 ∧ u.mem (dst small+1) = dirty (dst small+1) ∧
      t.mem 125 = 0 ∧ t.mem 2 = 0 ∧ t.mem 260 = 0 ∧ t.mem 261 = 0 ∧
      NoLoad (host broken) u (ticks 2) ∧
      ∀ i : Fin 2, ∀ v ∈ (run (host broken) (storeTick i.val) u).support,
        (host broken)[v.pc]? = some (.store 126 23) ∧ v.mem 23 = 0 := by
  obtain ⟨y, u, t, c⟩ := execute_case (x := small) (l := 1) (by decide) (by decide) broken dirty
  have short : Truncated [false] := ⟨by simp, 0, [false], rfl, by simp, by simp⟩
  have fr : Parse.Framing [true, false, true, true, false] [⟨[true], true⟩] [false] :=
    ⟨rfl, Or.inr short⟩
  have res := c.framed (by decide) fr
  have count : y.state.mem 11 = 1 := res.parsed.count
  have bad : y.state.mem 2 = 0 := res.flag
  have no : (Decode.readExit 2 (dst small) y).value = none := by
    simp [Decode.readExit, Decode.observe, bad]
  obtain ⟨loads, zero, row⟩ := c.saved.rejected no
  obtain ⟨_, _, call, hy⟩ := c.call
  have old := (call.saved hy).2.2 1 (by rw [count]; decide) (by decide)
  rw [below (by decide)] at old
  have source : y.state.mem (dst small) = -1 := (res.parsed.field 0 (by decide)).1
  refine ⟨y, u, t, c, count, res.parsed.flag,
    (c.saved.reload.frame _ (by decide)).trans source, (c.saved.reload.frame _ (by decide)).trans old,
    c.count, zero, row 0, row 1, loads, ?_⟩
  intro i v hv
  obtain ⟨_, hit, _, val⟩ := c.saved.store.store_at i hv
  rw [no] at val
  exact ⟨hit, val⟩

/-- A header of zero fails the gate. Both dirty source words and the
incoming shot count can be arbitrarily large relative to the window. -/
theorem dirty_rejection (l : ℕ) (pos : 0 < l) (dirty : ℕ → ℤ) :
    ∃ y u t, Case small [0] l dirty y u t ∧
      y.state.mem 225 = 0 ∧ t.mem 2 = 0 ∧ NoLoad (host [0]) u (ticks 2) ∧
      (∀ i : Fin 2, u.mem (dst small+i.val) = dirty (dst small+i.val) ∧
        t.mem (dst small+i.val) = dirty (dst small+i.val) ∧ t.mem (260+i.val) = 0) ∧
      t.time ≤ u.time + price (bank small) u.pc l 0 2 := by
  obtain ⟨y, u, t, c⟩ := execute_case (x := small) (by decide) pos [0] dirty
  obtain ⟨_, _, call, hy⟩ := c.call
  have hd : y.value.guest.mem 0 = 0 := c.guestWords 0 (by decide)
  have off : y.state.mem 225 = 0 := by
    have fail : Decode.marked (cap small.length) y.value.guest.mem ≠ true := by
      simp [Decode.marked, hd]
    obtain ⟨_, _, linked⟩ := call.linked
    obtain ⟨_, _, _, _, _, _, ret, _⟩ := linked y hy
    have b := ret.source.bit
    have keep := ret.frame 225 (by rw [Parse.Dynamic.mem_domain]; have : dst small = 276 := rfl; omega)
    rw [keep]
    rcases b with h | h
    · exact h
    · exact (fail (ret.source.gate.mp h)).elim
  obtain ⟨bad, _, old, _⟩ := call.failed_gate hy off
  have no : (Decode.readExit 2 (dst small) y).value = none := by
    simp [Decode.readExit, Decode.observe, bad]
  obtain ⟨loads, zero, row⟩ := c.saved.rejected no
  have elapsed := c.saved.store.move.time
  rw [no] at elapsed
  refine ⟨y, u, t, c, off, zero, loads, ?_, elapsed⟩
  intro i
  have eq := old i.val (by change i.val < 9; omega)
  rw [below (by change 276 + i.val < 285; omega)] at eq
  have clean : word small l dirty (dst small+i.val) = dirty (dst small+i.val) := by
    have ds : dst small = 276 := rfl
    have outEq : out small = 266 := rfl
    rw [word, ds, outEq]
    split_ifs <;> omega
  have same : u.mem (dst small+i.val) = dirty (dst small+i.val) :=
    (c.saved.reload.frame _ (by simp; have : dst small = 276 := rfl; omega)).trans (eq.trans clean)
  exact ⟨same, (c.saved.store.decoded _ (by omega)).trans same, row i⟩

def zeros := tagged [true, false, true, false, true]

/-- Two negative-zero fields are an accepted all-zero reply. Both loads
occur even though the resulting row agrees with a rejected row. -/
theorem accepted_zero (dirty : ℕ → ℤ) :
    ∃ y u t, Case small zeros 1 dirty y u t ∧
      (Decode.readExit 2 (dst small) y).value = some 0 ∧ t.mem 2 = 1 ∧
      t.mem 260 = 0 ∧ t.mem 261 = 0 ∧
      ∀ i : Fin 2, ∀ v ∈ (run (host zeros) (loadTick i.val) u).support,
        (host zeros)[v.pc]? = some (.load 23 22) ∧ v.mem (dst small+i.val) = 0 := by
  obtain ⟨y, u, t, c⟩ := execute_case (x := small) (l := 1) (by decide) (by decide) zeros dirty
  have yes : (Decode.readExit 2 (dst small) y).value = some 0 := by
    rw [c.raw]
    apply (Decode.reply_some_iff (by decide)).mpr
    exact ⟨[⟨[], true⟩, ⟨[], true⟩], stored c.guestWords, by decide, rfl⟩
  obtain ⟨ok, row, _, loads⟩ := c.saved.accepted yes
  exact ⟨y, u, t, c, yes, ok, row 0, row 1, loads⟩

def signed := tagged (true :: redundant)

/-- A full-capacity nine-bit reply with redundant high zero and signed
zero, at a shot count greater than the memory endpoint. -/
theorem noncanonical (dirty : ℕ → ℤ) :
    ∃ y u t, Case small signed 1000 dirty y u t ∧
      t.mem 2 = 1 ∧ t.mem 125 = 999 ∧ t.mem 260 = -1 ∧ t.mem 261 = 0 ∧
      t.mem (dst small) = -1 ∧ t.mem (dst small+1) = 0 ∧
      t.mem 228 = 262 ∧ Guest.Clean (bank small) t.mem := by
  obtain ⟨y, u, t, c⟩ := execute_case (x := small) (l := 1000) (by decide) (by decide) signed dirty
  have yes : (Decode.readExit 2 (dst small) y).value = some ![-1, 0] := by
    rw [c.raw]
    apply (Decode.reply_some_iff (by decide)).mpr
    exact ⟨[⟨[false, true], true⟩, ⟨[], true⟩], stored c.guestWords, by decide, rfl⟩
  obtain ⟨ok, row, src, _⟩ := c.saved.accepted yes
  exact ⟨y, u, t, c, ok, c.count, row 0, row 1, src 0, src 1,
    c.saved.ready.ptr, c.saved.ready.clean⟩

end CVPRelease.ShotStore.Boundary
