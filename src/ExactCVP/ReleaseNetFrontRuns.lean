import ExactCVP.ReleaseNetFrontActive

/-! # Exact return path, including both kinds of bin rejection -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

/-- A failed first guard costs three transitions. Failure at the second
guard also pays for the successful first jump. -/
def guardTicks (x : Tape n H) :=
  if u x ≤ H then
    if v x ≤ H then 1 + (1 + (15*(u x + 16) + 15*v x + 42)) else 4
  else 3

def ticks (x : Tape n H) := 25 * binBits H + 40 + guardTicks x

def reads (p : ℕ) (x : Tape n H) : Ticket.Reads :=
  binReads p x ++ if u x ≤ H ∧ v x ≤ H then activeReads p x else []

def budget (H : ℕ) := 25 * binBits H + 30 * H + 324

theorem ticks_le (x : Tape n H) : ticks x ≤ budget H := by
  unfold ticks budget guardTicks
  split_ifs <;> omega

theorem budget_le (H : ℕ) : budget H ≤ 55*H + 324 := by
  have := bin_le H
  unfold budget
  omega

def Answer (x : Tape n H) (m : LinftySVP.Algorithm.Memory) : Prop :=
  if u x ≤ H ∧ v x ≤ H then Outputs (modulus x) (multiplier x) 1 m else Outputs 0 0 0 m

/-- The saved bin words and the exact descriptor are unconditional.
A flag of one means only that both bins passed the padding check. -/
structure Result (p : ℕ) (x : Tape n H) (m : LinftySVP.Algorithm.Memory) : Prop
    extends Entry m p x where
  size : m 213 = (binBits H : ℤ)
  left : m 214 = (u x : ℤ)
  right : m 215 = (v x : ℤ)
  residue : m 223 = (resPtr p H : ℤ)
  reserved : m 224 = (Residue.budget n H 1 : ℤ)
  resident : TapeRAM.Resident m (resPtr p H) (residueBlock x)
  answer : Answer x m

theorem Result.good (r : Result p x m) (valid : u x ≤ H ∧ v x ≤ H) :
    Outputs (modulus x) (multiplier x) 1 m := by
  simpa only [Answer, ite_eq_left valid] using r.answer

theorem Result.bad (r : Result p x m) (invalid : H < u x ∨ H < v x) :
    Outputs 0 0 0 m := by
  have h : ¬(u x ≤ H ∧ v x ≤ H) := by omega
  simpa only [Answer, ite_eq_right h] using r.answer

theorem Result.active_iff (r : Result p x m) :
    m 220 = 1 ↔ u x ≤ H ∧ v x ≤ H := by
  by_cases h : u x ≤ H ∧ v x ≤ H
  · exact iff_of_true (r.good h).active h
  · rw [(r.bad (by omega)).active]
    simp [h]

theorem Result.padding_iff (r : Result p x m) :
    m 220 = 0 ↔ H < u x ∨ H < v x := by
  by_cases h : H < u x ∨ H < v x
  · exact iff_of_true (r.bad h).active h
  · rw [(r.good (by omega)).active]
    simp [h]

private theorem skip_path (w : Window) (m : LinftySVP.Algorithm.Memory) :
    Ticket.Path w activeWrites .skip m m 0 [] :=
  ⟨Steps.skip w m, fun _ s _ _ _ => .done s⟩

private theorem rejected (a : Decoded p x m) : Outputs 0 0 0 (m.update ctl 1) := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, a.flag, a.modZero, a.mulZero]

theorem guard_path (b : Bounds w p n H) (e : Entry m p x) (a : Decoded p x m) :
    ∃ z, Ticket.Path w activeWrites guardText m z (guardTicks x)
        (if u x ≤ H ∧ v x ≤ H then activeReads p x else []) ∧ Answer x z := by
  have paidU : ramBits (m 202) ≤ (w.env 0).width := by
    rw [a.testU]
    exact test_width b (word_width (firstBits x))
  have paidV : ramBits (m 203) ≤ (w.env 0).width := by
    rw [a.testV]
    exact test_width b (word_width (secondBits x))
  by_cases hu : u x ≤ H
  · have on : 0 < m 202 := by rw [a.testU]; omega
    by_cases hv : v x ≤ H
    · have yes : 0 < m 203 := by rw [a.testV]; omega
      obtain ⟨z, f, out⟩ := active_path b e a hu hv
      simp only [guardTicks, Answer, hu, hv, and_self, ite_true]
      exact ⟨z, Ticket.Path.positive (r := r[202]) on b.room paidU
        (Ticket.Path.positive (r := r[203]) yes b.room paidV f), out⟩
    · have off : ¬0 < m 203 := by rw [a.testV]; omega
      simp only [guardTicks, Answer, hu, hv, and_false, ite_true, ite_false]
      exact ⟨_, Ticket.Path.positive (r := r[202]) on b.room paidU
        (Ticket.Path.negative (r := r[203]) off b.room ctrl_mem paidV (skip_path w m)), rejected a⟩
  · have off : ¬0 < m 202 := by rw [a.testU]; omega
    simp only [guardTicks, Answer, hu, false_and, ite_false]
    exact ⟨_, Ticket.Path.negative (r := r[202]) off b.room ctrl_mem paidU (skip_path w m),
      rejected a⟩

/-- The same run certifies the exact breakpoint, all indirect accesses,
the preservation of the descriptor and tape, and the numeric outputs. -/
theorem front_path (b : Bounds w p n H) (e : Entry m p x) :
    ∃ z, Ticket.Path w writes frontText m z (ticks x) (reads p x) ∧ Result p x z := by
  obtain ⟨y, f, a⟩ := header_path b e
  have ey := e.frame b f.frame
  obtain ⟨z, g, out⟩ := guard_path b ey a
  have ez := ey.frame b (g.frame.mono active_sub)
  exact ⟨z, f.seq (Lookup.widenPath g active_sub), ez,
    (g.frame 213 (by simp)).trans a.size, (g.frame 214 (by simp)).trans a.left,
    (g.frame 215 (by simp)).trans a.right, (g.frame 223 (by simp)).trans a.residue,
    (g.frame 224 (by simp)).trans a.reserved, (ez.regions b).residue.data, out⟩

theorem front_runs (b : Bounds w p n H) (e : Entry m p x) :
    Runs w frontText m (budget H) writes (Result p x) := by
  obtain ⟨_, f, out⟩ := front_path b e
  exact f.runs (ticks_le x) out

theorem front_prefix (b : Bounds w p n H) (e : Entry m p x) :
    PrefixIn frontText m (ticks x) writes := by
  obtain ⟨_, f, _⟩ := front_path b e
  exact f.prefixIn

/-- Standalone call. All cells other than 210–212 and the given physical
tags may contain arbitrary signed integers. -/
theorem runs (away : ∀ j < NetTape.length n H, p+j ∉ writes) (e : Entry m p x) :
    Runs (window p n H) frontText m (55*H+324) writes (Result p x) := by
  obtain ⟨_, f, out⟩ := front_path (window_bounds away) e
  exact f.runs ((ticks_le x).trans (budget_le H)) out

#print axioms guardText
#print axioms ticks
#print axioms front_path
#print axioms front_prefix
#print axioms front_runs
#print axioms runs
end CVPRelease.NetFront
