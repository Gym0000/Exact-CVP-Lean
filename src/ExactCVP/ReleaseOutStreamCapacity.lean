import ExactCVP.ReleaseOutStreamPlaced

/-! # Exact slack and preservation throughout a placed execution -/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B

variable {w : Window} {H : Program} {s u : State} {a p k : ℕ} {reply : Bool} {xs : List ℤ}

/-- Number of magnitude digits consumed by all the fields together. -/
def digits (xs : List ℤ) := (xs.map bits).sum

theorem payload_length (xs : List ℤ) :
    (encode xs).length = 2 * digits xs + 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    have step : digits (z :: zs) = bits z + digits zs := rfl
    rw [length_cons, Writer.field_length, List.length_cons, step, ih]
    omega

theorem cost_digits (reply : Bool) (xs : List ℤ) :
    cost reply xs = 11 + 3*(lead reply).length + 26*xs.length + 15*digits xs := by
  have h := cost_eq reply xs
  rw [payload_length] at h
  omega

/-- Each unused digit saves both one unary tag and one binary tag. -/
theorem slack_eq (reply : Bool) (xs : List ℤ) (k : ℕ) :
    capacity reply xs.length k - (1+(message reply xs).length) =
      2 * (k*xs.length - digits xs) := by
  rw [capacity, message, List.length_append, payload_length,
    Nat.add_mul, Nat.mul_assoc 2 k]
  omega

def slack (reply : Bool) (p : ℕ) (xs : List ℤ) (k : ℕ) :=
  rg (p+1+(message reply xs).length) (2*(k*xs.length-digits xs))

theorem partition (wide : Widths xs k) (reply : Bool) (p : ℕ) :
    rg p (capacity reply xs.length k) =
      rg p (1+(message reply xs).length) ∪ slack reply p xs k := by
  unfold slack
  rw [← slack_eq, Nat.add_assoc p 1, ← rg_split, Nat.add_sub_of_le (wide.fits reply)]

theorem disjoint_slack (reply : Bool) (p : ℕ) (xs : List ℤ) (k : ℕ) :
    Disjoint (rg p (1+(message reply xs).length)) (slack reply p xs k) :=
  apart_disjoint (.inl (by omega))

/-- The source, caller registers and every spare word are unchanged even
during a field. This includes both nested passes through the magnitude. -/
theorem Placed.preserved_at
    (h : Placed w H s u (encoder reply) p (message reply xs) (cost reply xs))
    (layout : Layout w reply a p xs.length k) (wide : Widths xs k)
    (input : Input s.mem a p xs)
    {i : ℕ} (hi : i ≤ cost reply xs) {v : State} (hv : v ∈ (run H i s).support) :
    Input v.mem a p xs ∧
    (∀ b : ℕ, 216 ≤ b → b ≤ 255 → v.mem b = s.mem b) ∧
    ∀ b ∈ slack reply p xs k, v.mem b = s.mem b := by
  have fr := h.frame_at hi hv
  have low := layout.dstLow
  have keep (b : ℕ) (hb : (202 ≤ b ∧ b ≤ 204) ∨ (216 ≤ b ∧ b ≤ 255)) : v.mem b = s.mem b :=
    fr b (by rw [mem_writes, mem_scratch]; omega)
  refine ⟨⟨(keep 202 (by decide)).trans input.base, (keep 203 (by decide)).trans input.count,
    (keep 204 (by decide)).trans input.dest,
    wordsAt_frame input.data fr (protect_source layout.srcLow (layout.disjoint wide))⟩,
    fun b lo hi => keep b (.inr ⟨lo,hi⟩), ?_⟩
  intro b hb
  have start := (mem_rg.mp hb).1
  exact fr b (by rw [mem_writes, mem_scratch]; omega)

/-- Derived budget, arbitrary placement and real charges from just the two
addresses, a field count and a bound on the integers. The peak comparison
is conditional only on consistency of the initial accounting metadata. -/
theorem encoder_placed_of_bound (srcLow : 257 < a) (dstLow : 257 < p)
    (sep : Disjoint (rg a xs.length) (rg p (capacity reply xs.length k)))
    (input : Input s.mem a p xs) (wide : Widths xs k)
    (live : s.halted = false) (here : At H s.pc (code (encoder reply) s.pc)) :
    let budget := window reply a p xs.length k
    let charge := time budget (s.pc+(lowered (encoder reply)).size) reply xs.length k
    ∃ u, Placed budget H s u (encoder reply) p (message reply xs) (cost reply xs) ∧
      Stopped (a+xs.length) u.mem ∧ Input u.mem a p xs ∧
      u.time ≤ s.time + charge ∧ (WellFormed s → u.peak ≤ s.peak + 2*charge) := by
  obtain ⟨u, path, done, saved⟩ := encoder_placed (layout_window srcLow dstLow sep)
    input wide le_rfl live here
  exact ⟨u, path, done, saved, path.time_bound le_rfl (wide.cost_le reply),
    path.peak_bound le_rfl (wide.cost_le reply)⟩

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.cost_digits
#print axioms CVPRelease.OutStream.partition
#print axioms CVPRelease.OutStream.Placed.preserved_at
#print axioms CVPRelease.OutStream.encoder_placed_of_bound
