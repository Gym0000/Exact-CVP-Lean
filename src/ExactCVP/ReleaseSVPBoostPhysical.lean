import ExactCVP.ReleaseSVPBoostLaw

/-!
# The returning physical call as one step of repetition

The conditional law is about the flag and array at the actual return
state. Its observation is made before the next call can reuse the array.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff svpBits)
open CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program State Memory bits)
open RSA.RAM.Lib (WordsAt)
open ShortBits (cap)

variable {α : Type} {H S : Program} {F p out d m n T : ℕ} {s : State}
  {Q : Basis m n} {ν : PMF (Exit Mark)} {x : List Bool}

/-- Only an accepting flag authorizes reading the n cells. -/
def readWords (n d : ℕ) (cell : ℕ → ℤ) : Reply n :=
  if cell 2 = 1 then some fun i => cell (d + i.val) else none

theorem readWords_eq (n d : ℕ) (v : Memory) : readWords n d v = Decode.observe n d v := rfl

/-- Zero-axiom streaming update from a caller's physical memory lookup. -/
def consume (Q : Basis m n) (tie : Tie n) (a : Coeff n) (d : ℕ) (cell : ℕ → ℤ) : Coeff n :=
  update Q tie a (readWords n d cell)

theorem consume_eq (r : Decode.Run H S F p out d n s x T ν)
    {y : Exit Mark} (hy : y ∈ ν.support) (tie : Tie n) (a : Coeff n) :
    consume Q tie a d y.state.mem =
      update Q tie a (Decode.reply n (cap x.length) y.value.guest.mem) := by
  rw [consume, readWords_eq, r.observed hy]

/-- The entire tail, selection and customer are a single stochastic
continuation of the just-returned physical observation. -/
theorem bind_step (r : Decode.Run H S F p out d n s (svpBits Q) T ν) (k : ℕ)
    (pos : 0 < n) (rule : Tape n → Tie n) (K : Tape n → Coeff n → PMF α) :
    ν.bind (fun y => (tapes S Q T k).bind fun xs =>
      let ys := readWords n d y.state.mem :: xs
      K ys (select Q pos (rule ys) ys)) =
    (tapes S Q T (k+1)).bind (fun ys => K ys (select Q pos (rule ys) ys)) := by
  rw [tapes_succ, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  exact r.bind_kernel (fun a => (tapes S Q T k).bind fun xs =>
    K (a :: xs) (select Q pos (rule (a :: xs)) (a :: xs)))

/-- A real source for every accepted tuple. Old destination words cannot
supply an observed answer by themselves. -/
structure Observed (H : Program) (s : State) (d C : ℕ) (e : Exit (Reply n)) (z : Coeff n) :
    Prop where
  ok : e.state.mem 2 = 1
  count : e.state.mem 11 = ↑n
  table : WordsAt e.state.mem d (List.ofFn z)
  cells : ∀ i : Fin n, e.state.mem (d+i.val) = z i ∧ Decode.Stored H s e.ticks (d+i.val) (z i)
  words : (∑ j, (2 * bits (z j) + 2)) + 1 ≤ C

theorem observed_words (r : Decode.Run H S F p out d n s x T ν)
    {e : Exit (Reply n)} (he : e ∈ (ν.map (Decode.readExit n d)).support)
    {z : Coeff n} (hz : e.value = some z) : Observed H s d (cap x.length) e z := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  change Decode.observe n d y.state.mem = some z at hz
  have raw := (r.observed hy).symm.trans hz
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  have widths := Decode.reply_widths res.positive raw
  rw [Decode.observe] at hz
  split at hz
  · next ok =>
      obtain rfl := Option.some.inj hz
      refine ⟨ok, (r.accepted hy ok).2.2.1, ?_, fun i => ⟨rfl, r.stored hy ok i⟩, widths⟩
      intro i
      simp [Decode.readExit]
  · contradiction

/-- The deterministic, placed part of this very call has the full
structured certificate and both prefix and final write guarantees. -/
theorem decoder_text (r : Decode.Run H S F p out d n s x T ν)
    {y : Exit Mark} (hy : y ∈ ν.support) :
    ∃ a : Exit Mark, ∃ fs tail j,
      a.state.pc = Decode.entry s.pc S.length ∧ y.ticks = a.ticks + j ∧
      Decode.Returned H F out d n (cap x.length) y.value.guest.mem a.state y.state fs tail j ∧
      RSA.RAM.Lib.Compose.Runs (Decode.window F (cap x.length)) Decode.text a.state.mem
        (Decode.fuel (cap x.length)) (Parse.Dynamic.domain d fs.length)
        (Decode.Result n (cap x.length) out d y.value.guest.mem fs tail) ∧
      RSA.RAM.Lib.PrefixIn Decode.text a.state.mem j (Parse.Dynamic.domain d fs.length) ∧
      LinftySVP.Algorithm.Structured.SameOutside (Parse.Dynamic.domain d fs.length)
        a.state.mem y.state.mem := by
  obtain ⟨_, gate, linked⟩ := r.linked
  obtain ⟨a, ha, _, fs, tail, j, ret, ticks⟩ := linked y hy
  exact ⟨a, fs, tail, j, (gate.valid a ha).next, ticks, ret, ret.runs, ret.pre, ret.frame⟩

/-- A caller with per-exit physical continuations can replace their
marginals by the specified reply-dependent kernels. Clocks still add. -/
theorem step_segment (r : Decode.Run H S F p out d n s x T ν)
    {B : ℕ} (next : Exit (Reply n) → PMF (Exit α)) (K : Reply n → PMF α)
    (phys : ∀ e ∈ (ν.map (Decode.readExit n d)).support, Segment H e.state B (next e))
    (law : ∀ e ∈ (ν.map (Decode.readExit n d)).support, (next e).map Exit.value = K e.value) :
    Segment H s (Decode.ticks x.length T + B)
      (Flow.sequence (ν.map (Decode.readExit n d)) next) ∧
    (Flow.sequence (ν.map (Decode.readExit n d)) next).map Exit.value =
      (Decode.kernel S x T n).bind K := by
  obtain ⟨seg, eq⟩ := r.asSegment
  refine ⟨seg.seq phys, ?_⟩
  rw [Flow.marginal, ← eq]
  conv => rhs; rw [PMF.bind_map]
  exact Flow.bind_on law

#print axioms readWords
#print axioms consume
#print axioms readWords_eq
#print axioms consume_eq
#print axioms bind_step
#print axioms observed_words
#print axioms decoder_text
#print axioms step_segment

end CVPRelease.SVPBoost
