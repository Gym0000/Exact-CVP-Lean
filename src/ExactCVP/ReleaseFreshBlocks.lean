import ExactCVP.ReleaseFreshBranch

/-!
# Physical write prefixes of the full compiler blocks

The deterministic block has a library run certificate. For the random
block the first physical step is a PMF, and every supported intermediate
state enters the same certified deterministic text.
-/

namespace CVPRelease.Fresh

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest

def constText (d : ℕ) (v : ℤ) : Text :=
  block (.const ⟨224, by decide⟩ v :: suffixOps d 7)

def randBitText (d : ℕ) : Text :=
  block (.fairBit ⟨224, by decide⟩ :: suffixOps d 7)

theorem const_fragment (pc base : ℕ) (G : Program) (i d : ℕ) (v : ℤ) :
    fragment ctl (lowered (constText d v)) pc = Compile.block base G i (.const d v) := rfl

theorem randBit_fragment (pc base : ℕ) (G : Program) (i d : ℕ) :
    fragment ctl (lowered (randBitText d)) pc = Compile.block base G i (.randBit d) := rfl

def blockWrites (F j d : ℕ) : Finset ℕ := {224} ∪ suffixWrites F j d

variable {H : Program} {F d : ℕ} {m : Memory} {s t : State} {xs : List ℕ} {v : ℤ}

/-- The one-step split is valid for every state in the support of the
physical run, including both sides of the coin. -/
theorem block_prefix {op : Instr} (kind : op = .randBit 224 ∨ ∃ c, op = .const 224 c)
    (fetch : H[s.pc]? = some op)
    (tail : Placed H (s.pc+1) (Compile.dest d ++ logWrite ++ List.replicate 7 Compile.nop))
    (live : s.halted = false) (high : 257 ≤ F) (regs : Regs F xs.length s.mem) :
    WritePrefix H s 16 (blockWrites F xs.length d) := by
  intro k hk u hu running instr found a hit
  cases k with
  | zero =>
    have hus : u = s := (PMF.mem_support_pure_iff ..).mp hu
    subst u
    have hio : instr = op := Option.some.inj (found.symm.trans fetch)
    subst instr
    have target : writeTarget s.mem op = some 224 := by
      rcases kind with rfl | ⟨_, rfl⟩ <;> rfl
    exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Option.some.inj (hit.symm.trans target)))
  | succ k =>
    rw [Nat.add_comm, run_add] at hu
    obtain ⟨w, hw, hu⟩ := (PMF.mem_support_bind_iff ..).mp hu
    have first : ∃ c e, w = writeState s 224 c e := by
      rcases kind with rfl | ⟨c, rfl⟩
      · rw [coin_run live fetch] at hw
        obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
        exact ⟨bitValue b, 0, rfl⟩
      · rw [run_one, step_const H s _ _ live fetch, PMF.mem_support_pure_iff] at hw
        exact ⟨c, bits c, hw⟩
    obtain ⟨c, e, rfl⟩ := first
    obtain ⟨_, path⟩ := write_suffix (s := s) tail high regs c e
    exact Finset.mem_union_right _ (path.writes k (by omega) u hu running instr found a hit)

theorem const_prefix (high : 257 ≤ F) (regs : Regs F xs.length m) (d : ℕ) (v : ℤ) :
    PrefixIn (constText d v) m 16 (blockWrites F xs.length d) := by
  intro H s hm live pl
  subst m
  obtain ⟨fetch, tail⟩ := split_block (.const 224 v) d pl
  exact block_prefix (.inr ⟨v, rfl⟩) fetch tail live high regs

theorem randBit_prefix (high : 257 ≤ F) (regs : Regs F xs.length m) (d : ℕ) :
    PrefixIn (randBitText d) m 16 (blockWrites F xs.length d) := by
  intro H s hm live pl
  subst m
  obtain ⟨fetch, tail⟩ := split_block (.randBit 224) d pl
  exact block_prefix (.inl rfl) fetch tail live high regs

/-- The entire literal block is deterministic, so its library certificate
includes the first write as well as the journal and padding. -/
theorem const_runs (high : 257 ≤ F) (regs : Regs F xs.length m) (d : ℕ) (v : ℤ) :
    ∃ w, Runs w (constText d v) m 16 (blockWrites F xs.length d)
      (fun u => u = suffixMem F xs (m.update 224 v) d v) := by
  refine runs_of_block (ops := .const ⟨224, by decide⟩ v :: suffixOps d 7) ?_
    (const_prefix high regs d v) ?_
  · intro op hop r
    rcases List.mem_cons.mp hop with rfl | rest
    · intro h
      cases h
    · exact suffix_deterministic d 7 op rest r
  · intro H s hm live pl
    subst m
    change At H s.pc (fragment ctl (lowered (constText d v)) s.pc) at pl
    rw [const_fragment _ s.pc H 0] at pl
    obtain ⟨t, host, path⟩ := const_exec pl live high regs
    exact ⟨t, host, path.mem⟩

/-- This frame holds separately for each final coin state. -/
theorem block_outside {extra : ℕ}
    (path : SuffixRun H (writeState s 224 v extra) F xs d v 7 t)
    (high : 257 ≤ F) (regs : Regs F xs.length s.mem) :
    SameOutside (blockWrites F xs.length d) s.mem t.mem := by
  have last := path.outside high (write_regs regs v) (by
    change s.mem.update 224 v 224 = v
    simp)
  exact (SameOutside.update_singleton s.mem 224 v).union_trans last

end CVPRelease.Fresh
