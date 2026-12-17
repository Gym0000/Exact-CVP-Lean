import ExactCVP.ReleaseShotStoreCall

/-!
# A relocated host for physical boundary cases

The previous row is at 258, the current one at 260, and the query
begins at 262. Every buffer abuts its successor. The caller places a
random instruction immediately at the return PC. Only the guest bank
is initialized to zero outside the calling convention.
-/

namespace CVPRelease.ShotStore.Boundary

open LinftySVP.Algorithm (Program Memory State init loadBits loadBits_bit execute)
open CVPRelease.Flow (Exit)
open Simulation (Mark)
open SVPBoost (Ready)
open ShortBits (cap)
open Decode.Boundary (guest Resident writer_trial tagged stored)

def host (ws : List ℤ) : Program :=
  [.halt, .halt, .halt] ++ shotCode (guest ws) 3 ++ [.randBit 30, .halt]

def out (x : List Bool) := 263 + x.length
def dst (x : List Bool) := out x + 1 + cap x.length
def bank (x : List Bool) := dst x + cap x.length

noncomputable def word (x : List Bool) (l : ℕ) (dirty : ℕ → ℤ) (a : ℕ) : ℤ :=
  if a = 12 then 2
  else if a = 13 then dst x
  else if a = 14 then 262
  else if a = 15 then 0
  else if a = 125 then l
  else if a = 126 then 260
  else if a = 216 then out x
  else if a = 220 then bank x
  else if a = 228 then 262
  else if 262 ≤ a ∧ a < out x then loadBits x (a-262)
  else dirty a

noncomputable def initial (x : List Bool) (l : ℕ) (dirty : ℕ → ℤ) : Memory :=
  Finsupp.onFinset (Finset.range (bank x)) (fun a => if a < bank x then word x l dirty a else 0)
    (by intro a ha; rw [Finset.mem_range]; by_contra h; simp [h] at ha)

noncomputable def start (x : List Bool) (l : ℕ) (dirty : ℕ → ℤ) : State :=
  { init (initial x l dirty) with pc := 3, time := 73 }

variable {x bs tail : List Bool} {l a : ℕ} {dirty : ℕ → ℤ} {ws : List ℤ}
  {y : Exit Mark} {u t : State}

theorem below (ha : a < bank x) : (start x l dirty).mem a = word x l dirty a := by
  change initial x l dirty a = _
  simp [initial, ha]

theorem source (len : 2 ≤ x.length) (l : ℕ) (dirty : ℕ → ℤ) :
    Ready (bank x) 262 (out x) (dst x) 2 (start x l dirty) x ∧
    (start x l dirty).mem 125 = (l : ℤ) ∧ (start x l dirty).mem 126 = 260 := by
  have bound : 263+x.length < bank x := by unfold bank dst out; omega
  have low (a : ℕ) (ha : a ≤ 262) : (start x l dirty).mem a = word x l dirty a :=
    below (by omega)
  have head : (start x l dirty).mem 262 = (x.length : ℤ) := by
    rw [low _ le_rfl]
    simp [word, out]
    omega
  have tags : Pilot.B.Tagged (start x l dirty).mem (262+1) x := by
    intro i
    have hi : 262+1+i.val < out x := by unfold out; omega
    rw [below (by unfold out at hi; omega)]
    have sub : 262+1+i.val-262 = 1+i.val := by omega
    simp [word, hi, sub, show 262 ≤ 262+1+i.val by omega, loadBits_bit, Pilot.B.tag,
      show 262+1+i.val ≠ 12 by omega, show 262+1+i.val ≠ 13 by omega,
      show 262+1+i.val ≠ 14 by omega, show 262+1+i.val ≠ 15 by omega,
      show 262+1+i.val ≠ 125 by omega, show 262+1+i.val ≠ 126 by omega,
      show 262+1+i.val ≠ 216 by omega, show 262+1+i.val ≠ 220 by omega,
      show 262+1+i.val ≠ 228 by omega]
  have clean : Guest.Clean (bank x) (start x l dirty).mem := by
    intro i hi
    change initial x l dirty i = 0
    simp [initial, Nat.not_lt.mpr hi]
  refine ⟨⟨⟨⟨⟨rfl, le_rfl, ?_, ?_, by omega, by decide, by omega, head, tags, clean⟩,
    ?_, le_rfl, Nat.le_add_right ..⟩, by decide, by decide, len, ?_, ?_, le_rfl, le_rfl⟩,
    ?_, ?_⟩, ?_, ?_⟩
  all_goals rw [low _ (by decide)]; rfl

/-- A witness for the whole physical call, including its actual guest,
decoded exit, reload, row stores and untouched random continuation. -/
structure Case (x : List Bool) (ws : List ℤ) (l : ℕ) (dirty : ℕ → ℤ)
    (y : Exit Mark) (u t : State) : Prop where
  call : ∃ T ν, Decode.Run (host ws) (guest ws) (bank x) 262 (out x) (dst x) 2
    (start x l dirty) x T ν ∧ y ∈ ν.support
  guestWords : Resident 0 ws y.value.guest.mem
  saved : Saved (host ws) (bank x) 262 (out x) (dst x) 260 l x (start x l dirty)
    (Decode.readExit 2 (dst x) y) u t
  old : t.mem 258 = dirty 258 ∧ t.mem 259 = dirty 259
  count : t.mem 125 = ((l-1 : ℕ) : ℤ)
  next : t.mem 126 = 262
  successor : (host ws)[t.pc]? = some (.randBit 30)

theorem execute_case (len : 2 ≤ x.length) (pos : 0 < l) (ws : List ℤ) (dirty : ℕ → ℤ) :
    ∃ y u t, Case x ws l dirty y u t := by
  obtain ⟨st, left, ptr⟩ := source len l dirty
  obtain ⟨T, trial, data⟩ := writer_trial x ws
  have pl : Guest.Placed (host ws) (start x l dirty).pc
      (shotCode (guest ws) (start x l dirty).pc) :=
    shot_placed [.halt, .halt, .halt] _ [.randBit 30, .halt]
  obtain ⟨μ, path⟩ := shot (dest := 260) st (by decide) (by decide) left ptr pos pl trial.1
  obtain ⟨z, hz⟩ := μ.support_nonempty
  obtain ⟨ν, call, tr⟩ := path.trace
  obtain ⟨y, hy, u, _, _, _, saved⟩ := tr z hz
  have raw : Simulation.result y ∈ (execute (guest ws) x (T+1)).support := by
    rw [← call.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  have low : 259 < bank x := by unfold bank dst out; omega
  refine ⟨y, u, z.state, ⟨T, ν, call, hy⟩, data _ raw, saved, ⟨?_, ?_⟩,
    saved.store.result.left, saved.store.result.ptr, ?_⟩
  · rw [saved.prior 258 (by decide) (by decide), below (by omega)]
    rfl
  · rw [saved.prior 259 (by decide) (by decide), below low]
    rfl
  · let front : Program := [.halt, .halt, .halt] ++ shotCode (guest ws) 3
    have pc : z.state.pc = front.length := by
      unfold front
      rw [List.length_append]
      exact (path.result hz).2.1
    change (front ++ [.randBit 30, .halt])[z.state.pc]? = _
    rw [pc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

theorem Case.framed {fs : List CVPBase.Encoding.Signed}
    (c : Case x (tagged (true :: bs)) l dirty y u t)
    (fit : (true :: bs).length ≤ cap x.length) (fr : Parse.Framing bs fs tail) :
    Decode.Result 2 (cap x.length) (out x) (dst x) y.value.guest.mem fs tail y.state.mem := by
  obtain ⟨_, _, call, hy⟩ := c.call
  obtain ⟨gs, rest, res⟩ := (call.valid y hy).result
  have split := res.parsed.split
  rw [Decode.stream_eq (stored c.guestWords) fit] at split
  obtain ⟨rfl, rfl⟩ := split.unique fr
  exact res

theorem Case.raw (c : Case x ws l dirty y u t) :
    (Decode.readExit 2 (dst x) y).value = Decode.reply 2 (cap x.length) y.value.guest.mem := by
  obtain ⟨_, _, call, hy⟩ := c.call
  exact call.observed hy

end CVPRelease.ShotStore.Boundary
