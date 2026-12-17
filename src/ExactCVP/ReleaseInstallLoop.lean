import ExactCVP.ReleaseInstallIteration

/-!
# The complete deterministic loop in the caller's program

After i iterations the counter is i, the first i logical words are installed,
and no write outside the scratch set and the first 2*i physical cells has
occurred. The PC is the backward target until the last test falls through.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest


def ticks (i : ℕ) : ℕ := 3 + 12*i

def area (F i : ℕ) : Finset ℕ := scratch ∪ rg F (2*i)

theorem ticks_succ (i : ℕ) : ticks (i+1) = ticks i + 12 := by unfold ticks; omega

@[simp] theorem mem_area {F i a : ℕ} :
    a ∈ area F i ↔ a ∈ scratch ∨ (F ≤ a ∧ a < F+2*i) := by
  rw [area, Finset.mem_union, mem_rg]

theorem area_mono (F i : ℕ) : area F i ⊆ area F (i+1) := by
  intro a ha
  rw [mem_area, mem_scratch] at ha ⊢
  omega

theorem pair_area (F i : ℕ) : pairWrites F i ⊆ area F (i+1) := by
  intro a ha
  simp only [pairWrites, Log.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_scratch, data, slot] at ha
  rw [mem_area, mem_scratch]
  omega

noncomputable section

variable {H : Program} {s t u : State} {F p i k a : ℕ} {x : List Bool}

/-- Price of the actual prefix ending just after the i-th backward test. -/
def charge (F p pc : ℕ) (x : List Bool) (i : ℕ) : ℕ :=
  36 + addressBits p + addressBits x.length +
    ∑ j ∈ Finset.range i, roundCharge F p (pc+3) x j

theorem charge_succ (F p pc : ℕ) (x : List Bool) (i : ℕ) :
    charge F p pc x (i+1) = charge F p pc x i + roundCharge F p (pc+3) x i := by
  simp only [charge, Finset.sum_range_succ, Nat.add_assoc]

/-- The placement and initial data needed by the physical path. -/
structure Start (H : Program) (F p : ℕ) (s : State) (x : List Bool) : Prop
    extends Layout F p x s.mem where
  placed : Placed H s.pc (code s.pc)
  live : s.halted = false
  clean : Clean F s.mem

/-- A prefix of the one fixed host run, including the actual branch PC. -/
structure Checkpoint (H : Program) (F p : ℕ) (x : List Bool) (i : ℕ) (s t : State) : Prop where
  path : run H (ticks i) s = PMF.pure t
  live : t.halted = false
  pc : t.pc = if i ≤ x.length then s.pc + 3 else s.pc + 15
  front : Front F p x i t.mem
  writes : WritePrefix H s (ticks i) (area F i)
  time : t.time = s.time + charge F p s.pc x i

theorem Checkpoint.next (c : Checkpoint H F p x i s t) (hi : i ≤ x.length)
    (placed : Placed H s.pc (code s.pc)) :
    ∃ u, Iteration H F p x i t u := by
  apply iteration _ c.live c.front hi
  rw [c.pc, ite_eq_left hi]
  exact (Log.split_placed placed).2

theorem Checkpoint.extend (c : Checkpoint H F p x i s t) (hi : i ≤ x.length)
    (r : Iteration H F p x i t u) : Checkpoint H F p x (i+1) s u := by
  have pc : t.pc = s.pc + 3 := c.pc.trans (ite_eq_left hi)
  refine ⟨?_, r.live, ?_, r.result.toFront, ?_, ?_⟩
  · rw [ticks_succ, run_add, c.path, PMF.pure_bind, r.path]
  · rw [r.pc, pc]
    split <;> split <;> omega
  · rw [ticks_succ]
    exact writePrefix_append c.path (writePrefix_mono c.writes (area_mono F i))
      (writePrefix_mono r.writes (pair_area F i))
  · rw [r.time, c.time, pc, charge_succ, Nat.add_assoc]

theorem Start.checkpoint (h : Start H F p s x) (hi : i ≤ x.length+1) :
    ∃ t, Checkpoint H F p x i s t := by
  induction i with
  | zero =>
    obtain ⟨t, run, live, pc, ⟨cur, clean⟩, _, pre, time⟩ :=
      init_exec h.toLayout h.clean h.live (Log.split_placed h.placed).1
    exact ⟨t, run, live, by simp [pc], front_zero cur clean,
      writePrefix_mono pre Finset.subset_union_left, by simpa [charge] using time⟩
  | succ i ih =>
    have step : i ≤ x.length := Nat.le_of_succ_le_succ hi
    obtain ⟨t, c⟩ := ih (by omega)
    obtain ⟨u, r⟩ := c.next step h.placed
    exact ⟨u, c.extend step r⟩

/-- The entire host run can be split at the start of any requested word. -/
theorem Start.at_word (h : Start H F p s x) (hi : i ≤ x.length) :
    ∃ t u, Checkpoint H F p x i s t ∧ Iteration H F p x i t u ∧
      Checkpoint H F p x (i+1) s u := by
  obtain ⟨t, c⟩ := h.checkpoint (i := i) (by omega)
  obtain ⟨u, r⟩ := c.next hi h.placed
  exact ⟨t, u, c, r, c.extend hi r⟩

theorem Start.word_hit (h : Start H F p s x) (hi : i ≤ x.length) (hk : k < 12) (ha : F ≤ a) :
    Hit H s (ticks i + k) a ↔ (k = 5 ∧ a = data F i) ∨ (k = 9 ∧ a = slot F i) := by
  obtain ⟨_, _, c, r, _⟩ := h.at_word hi
  rw [hit_shift c.path, r.hit_iff hk ha]

/-- Exact offsets and physical targets of all bank writes, including writes of zero. -/
def Trace (H : Program) (s : State) (F n : ℕ) : Prop :=
  ∀ k < ticks n, ∀ a ≥ F, Hit H s k a ↔
    ∃ i < n, (k = ticks i + 5 ∧ a = data F i) ∨ (k = ticks i + 9 ∧ a = slot F i)

theorem Start.trace (h : Start H F p s x) : Trace H s F (x.length+1) := by
  intro k hk a ha
  constructor
  · intro hit
    have first : 3 ≤ k := by
      by_contra! early
      obtain ⟨_, _, _, _, _, _, pre, _⟩ :=
        init_exec h.toLayout h.clean h.live (Log.split_placed h.placed).1
      exact not_hit_scratch pre early (h.high.trans ha) hit
    let j := (k-3)/12
    have hj : j ≤ x.length := by unfold ticks at hk; dsimp [j]; omega
    have cut : ticks j ≤ k := by unfold ticks; dsimp [j]; omega
    have rem : k - ticks j < 12 := by unfold ticks; dsimp [j]; omega
    have atj : Hit H s (ticks j + (k-ticks j)) a := by rwa [Nat.add_sub_of_le cut]
    refine ⟨j, Nat.lt_succ_of_le hj, ?_⟩
    rcases (h.word_hit hj rem ha).mp atj with ⟨off, addr⟩ | ⟨off, addr⟩
    · exact Or.inl ⟨by omega, addr⟩
    · exact Or.inr ⟨by omega, addr⟩
  · rintro ⟨j, hj, ⟨rfl, addr⟩ | ⟨rfl, addr⟩⟩
    · exact (h.word_hit (Nat.le_of_lt_succ hj) (by decide) ha).mpr (Or.inl ⟨rfl, addr⟩)
    · exact (h.word_hit (Nat.le_of_lt_succ hj) (by decide) ha).mpr (Or.inr ⟨rfl, addr⟩)

theorem run_well (wf : WellFormed s) (mem : t ∈ (run H k s).support) : WellFormed t := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp mem
    exact wf
  | succ k ih =>
    obtain ⟨v, hv, ht⟩ := (PMF.mem_support_bind_iff ..).mp mem
    exact ih (step_wellFormed H s v wf hv) ht

theorem Checkpoint.member (c : Checkpoint H F p x i s t) : t ∈ (run H (ticks i) s).support := by
  rw [c.path, PMF.mem_support_pure_iff]

theorem Checkpoint.outside (c : Checkpoint H F p x i s t) :
    SameOutside (area F i) s.mem t.mem :=
  c.writes.frame _ le_rfl _ c.member

theorem frame_of_outside {m v : Memory} (fr : SameOutside (area F i) m v) :
    Frame F m v := by
  intro a ha away
  exact fr a (by rw [mem_area, mem_scratch]; omega)

theorem Checkpoint.entry (c : Checkpoint H F p x (x.length+1) s t) (wf : WellFormed s) :
    Invoke.Entry F (s.pc + (code s.pc).length) t x (List.range (x.length+1)) := by
  refine ⟨c.front.high, c.live, by simpa using c.pc, run_well wf c.member, ?_, ?_⟩
  · rw [List.length_range]
    exact c.front.regs
  · simpa only [copied_all] using c.front.image

end
end CVPRelease.Install
