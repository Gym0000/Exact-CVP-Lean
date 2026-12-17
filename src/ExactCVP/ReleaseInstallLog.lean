import ExactCVP.ReleaseInstallPrep

/-!
# Committing one data and journal pair

The block is the existing six-instruction log writer. Its two indirect
writes land at consecutive physical addresses, even for the zero header.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose CVPRelease.Guest


def logOps : Ops :=
  [.store ⟨223, by decide⟩ ⟨224, by decide⟩,
   .add ⟨225, by decide⟩ ⟨221, by decide⟩ ⟨221, by decide⟩,
   .add ⟨225, by decide⟩ ⟨225, by decide⟩ ⟨220, by decide⟩,
   .add ⟨225, by decide⟩ ⟨225, by decide⟩ ⟨222, by decide⟩,
   .store ⟨225, by decide⟩ ⟨223, by decide⟩,
   .add ⟨221, by decide⟩ ⟨221, by decide⟩ ⟨222, by decide⟩]

def logText : Text := block logOps

def bodyText : Text := .seq prepText logText

theorem log_lower (pc : ℕ) : fragment ctl (lowered logText) pc = logWrite := rfl

theorem body_lower (pc : ℕ) :
    fragment ctl (lowered bodyText) pc = prepCode ++ logWrite := rfl

def pairWrites (F i : ℕ) : Finset ℕ := scratch ∪ Log.writes F i i

noncomputable section

variable {F p i : ℕ} {x : List Bool} {m : Memory} {s t : State} {H : Program}

theorem log_safe (h : Prepared F p x i m) (hi : i ≤ x.length) :
    safeBlock (win F) logOps m := by
  have hF := h.high
  have hn := h.fits
  have hd : F ≤ data F i := CVPRelease.Heap.le_data F i
  have hs : F ≤ slot F i := CVPRelease.Heap.le_slot F i
  have de : data F i < (win F).hi := by change F+2*i < 3*F+1; omega
  have se : slot F i < (win F).hi := by change F+2*i+1 < 3*F+1; omega
  have reg : 225 < (win F).hi := by change 225 < 3*F+1; omega
  have w (a : ℕ) (ha : a ≤ 3*F+1) := width_of_le (F := F) (a := a) ha
  have hw := (payload_bits h.toLayout hi).trans (w F (by omega))
  have one : bits (1 : ℤ) ≤ ((win F).env 0).width := w 1 (by omega)
  have two : (i : ℤ) + i = 2 * (i : ℤ) := by omega
  have dest : 2 * (i : ℤ) + F = (data F i : ℤ) := by unfold data; omega
  have tail : (data F i : ℤ) + 1 = (slot F i : ℤ) := by unfold data slot; omega
  simp [logOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
    operands, Op.eval, Finsupp.update_apply, h.base, h.regs.2.1, h.regs.2.2, h.value,
    h.dest, two, dest, tail, show 221 ≠ data F i by omega, show 222 ≠ data F i by omega,
    show 220 ≠ data F i by omega, show 223 ≠ data F i by omega, show 221 ≠ slot F i by omega,
    show 222 ≠ slot F i by omega, de, se, reg, hw, one, w F (by omega), w i (by omega),
    show bits (2 * (i : ℤ)) ≤ ((win F).env 0).width by
      simpa using (word (F := F) (a := 2*i) (by omega)), w (data F i) de.le, w (slot F i) se.le]
  omega

/-- All register, heap, and branch facts just before the positive test. -/
structure Logged (F p : ℕ) (x : List Bool) (i : ℕ) (m : Memory) : Prop
    extends Front F p x (i+1) m where
  more : m 229 = ((x.length-i : ℕ) : ℤ)
  stored : m (data F i) = loadBits x i
  logged : m (slot F i) = (data F i : ℤ)

theorem Prepared.commit (h : Prepared F p x i s.mem)
    (placed : Placed H s.pc logWrite) (live : s.halted = false) :
    Log.Execution H s F (List.range i) s.mem i (loadBits x i)
      (Log.finalState F (List.range i) s i (loadBits x i)) :=
  Log.logWrite_exec placed live rfl h.high (by rw [List.length_range]; exact h.regs) h.dest h.value

theorem logged_of_execution (h : Prepared F p x i m)
    (e : Log.Execution H s F (List.range i) m i (loadBits x i) t) :
    Logged F p x i t.mem := by
  have hF := h.high
  have keep := h.toLayout.keep (u := t.mem) (by
    intro a ha away
    rw [mem_scratch] at away
    exact e.low a ha (by omega) (by omega))
  refine ⟨⟨⟨keep, by simpa only [List.length_range] using e.regs,
    (e.low 226 (by omega) (by decide) (by decide)).trans h.last⟩, ?_⟩,
    (e.low 229 (by omega) (by decide) (by decide)).trans h.more, e.stored,
    by simpa only [List.length_range] using e.logged⟩
  rw [e.mem, copied_succ, List.range_succ]
  exact CVPRelease.Heap.image_update_low (CVPRelease.Heap.image_update_low
    (CVPRelease.Heap.appendWrite_image h.image _ _) (by omega) _) (by omega) _

theorem log_prefix (h : Prepared F p x i m) :
    PrefixIn logText m 6 (Log.writes F i i) := by
  intro H s hm live placed
  subst m
  simpa only [List.length_range] using (h.commit (H := H) placed live).writePrefix

/-- Identify the Kit block's resulting memory by uniqueness of the physical run.
The operational lemma for the writer applies at every placement. -/
theorem log_runs (h : Prepared F p x i m) (hi : i ≤ x.length) :
    Runs (win F) logText m 6 (Log.writes F i i) (Logged F p x i) := by
  have steps : Steps (win F) logText m (evalBlock logOps m) 6 :=
    Steps.block logOps (log_safe h hi)
  obtain ⟨t, mem, _, _, span⟩ := steps (init m) rfl
  have place : At logWrite (init m).pc (fragment ctl (lowered logText) (init m).pc) :=
    At.self logWrite
  have e := Prepared.commit (s := init m) h (H := logWrite) place rfl
  have path := (span logWrite rfl place _ le_rfl).run
  have eq : t = Log.finalState F (List.range i) (init m) i (loadBits x i) := by
    have ht : t ∈ (run logWrite 6 (init m)).support := by rw [path, PMF.mem_support_pure_iff]
    rwa [e.run_eq, PMF.mem_support_pure_iff] at ht
  refine ⟨_, 6, steps, le_rfl, ?_, ?_, log_prefix h⟩
  · rw [← mem, eq]
    exact logged_of_execution h e
  · rw [← mem, eq]
    simpa only [List.length_range, init, FasterSVP.RAM.init] using e.outside

theorem body_runs (h : Front F p x i m) (hi : i ≤ x.length) :
    Runs (win F) bodyText m 11 (pairWrites F i) (Logged F p x i) :=
  (prep_runs h hi).seq (fun _ _ ready => log_runs ready hi)

theorem body_prefix (h : Front F p x i m) (hi : i ≤ x.length) :
    PrefixIn bodyText m 11 (pairWrites F i) :=
  prefixIn_seq (Steps.block prepOps (prep_safe h.toCursor hi))
    (prefixIn_block prepOps (prep_safe h.toCursor hi) (prep_writes m))
    (log_prefix (prep_post h hi))

end
end CVPRelease.Install
