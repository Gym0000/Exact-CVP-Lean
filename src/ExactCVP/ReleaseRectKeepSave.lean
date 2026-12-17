import ExactCVP.ReleaseRectKeepBlock

/-! # Reserving the bank and establishing the shifted physical call -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp, writeAddress → writeAddr

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

variable {F w : ℕ}

/-- Spill cells in increasing register order, relative to the original entry memory. -/
def Saved (F : ℕ) (m u : Memory) : Prop :=
  ∀ i < 66, u (F+i) = m (134+i)

theorem advance_checked (hi : 265 ≤ F) (room : F+66 ≤ W.hi) (old : m 126 = (F : ℤ)) :
    ∃ u, Spill.Checked W advance m u {20,126} ∧ u 126 = ((F+66 : ℕ) : ℤ) := by
  have base := RecoverRows.addr (W := W) (show F ≤ W.hi by omega)
  have small : 7 ≤ (W.env 0).width := address_word (i := 66) (by omega)
  have safe : safeBlock W advance m := by
    simp [advance, safeBlock, safeOp, Named.Op.lower, instr, evalOp,
      operands, memoryAddresses, Finsupp.update_apply, old, base]
    repeat' apply And.intro
    all_goals first | exact small | omega
  have wr : writesIn {20,126} advance m := by
    simp [advance, writesIn, Named.Op.lower, writeAddr]
  refine ⟨_, ⟨safe, wr, rfl⟩, ?_⟩
  simp [advance, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, old]

theorem enter_checked (hi : 265 ≤ F) (room : F+66 ≤ W.hi) (old : m 126 = (F : ℤ))
    (wide : width m ≤ W.width) :
    ∃ u, Spill.Checked W enterOps m u (enterWrites F) ∧
      u 126 = ((F+66 : ℕ) : ℤ) ∧ Saved F m u := by
  have high : 258 ≤ F := by omega
  have fit : Spill.Fits .save F regs m W.width := (Spill.width_le_iff.mp wide)
  obtain ⟨v, save, order⟩ := Spill.checked valid high old (by rw [count]; exact room) fit
  have kept : v 126 = (F : ℤ) := (save.frame _ (valid.pointer high)).trans old
  obtain ⟨u, add, top⟩ := advance_checked hi room kept
  have sub : ({20,126} : Finset ℕ) ⊆ enterWrites F := by
    intro i h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [mem_enter]
    omega
  refine ⟨u, (save.enlarge (Finset.subset_insert ..)).append (add.enlarge sub), top, ?_⟩
  intro i lt
  have bound : i < regs.length := by rw [count]; exact lt
  have eq : v (F+i) = m regs[i].val := order i bound
  rw [index] at eq
  exact (add.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans eq

/-- All old data stay in their original regions. Cleaning after the shift uses
the input clean tail only beyond the 66 words actually written. -/
theorem shifted_raw (r : Raw p C D R h m) (fr : SameOutside (enterWrites p.free) m u)
    (next : u 126 = ((p.free+66 : ℕ) : ℤ)) : Raw (shifted p) C D R h u := by
  have hi := r.space.high
  have data := r.data.keep (u := u) r.space (fun i _ _ => fr i (by rw [mem_enter]; omega))
  refine ⟨shifted_space r.space, ?_, r.represents, ⟨data.coeff, data.mid, data.diff,
    data.other, data.shift, data.x, data.y, data.z⟩, ?_⟩
  · have ports := r.ports
    cases ports
    constructor
    case free => exact next
    all_goals
      rwa [fr _ (by rw [mem_enter]; omega)]
  · intro i lo
    change p.free+66 ≤ i at lo
    exact (fr _ (by rw [mem_enter]; omega)).trans (r.clean i (by omega))

/-- The live call point is 200 instructions past entry. -/
structure Entry (H : Program) (p : Bank) (C : Twice.Cleared d n)
    (D : RecoverRows.Arrays n a b q) (R : Twice.Tables n a b c) (h : Spec.Coeff n)
    (s t : State) : Prop where
  input : Raw p C D R h s.mem
  path : BlockRun (window p.free c (width s.mem)) enterOps 200 (enterWrites p.free) H s t
  saved : Saved p.free s.mem t.mem
  ready : Raw (shifted p) C D R h t.mem

theorem enter_placed (r : Raw p C D R h s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc enterCode) :
    ∃ t, Entry H p C D R h s t := by
  obtain ⟨u, cert, next, saved⟩ :=
    enter_checked (W := window p.free c (width s.mem)) r.space.high (le_max_left ..)
      r.ports.free le_rfl
  obtain ⟨t, path, eq⟩ := place cert enter_length live site
  subst u
  exact ⟨t, r, path, saved, shifted_raw r path.frame next⟩

theorem Entry.runs (e : Entry H p C D R h s t) :
    Runs (window p.free c (width s.mem)) enterText s.mem 200 (enterWrites p.free)
      (fun u => u = t.mem ∧ Raw (shifted p) C D R h u ∧ Saved p.free s.mem u) ∧
    PrefixIn enterText s.mem 200 (enterWrites p.free) ∧
    SameOutside (enterWrites p.free) s.mem t.mem :=
  ⟨e.path.exactRun.runs ⟨rfl, e.ready, e.saved⟩, e.path.writes, e.path.frame⟩

theorem handoff (r : Raw p C D R h s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ t, Entry H p C D R h s t ∧
      Guest.Placed H t.pc (RectSetup.program t.pc Z) ∧
      Guest.Placed H (t.pc+(RectSetup.program t.pc Z).length) leaveCode := by
  unfold program at site
  obtain ⟨t, entry⟩ := enter_placed r live (Compile.placed_left site)
  have rest := Compile.placed_right site
  rw [enter_size, ← entry.path.pc] at rest
  exact ⟨t, entry, Compile.placed_left rest, Compile.placed_right rest⟩

#print axioms enter_checked
#print axioms shifted_raw
#print axioms enter_placed
#print axioms Entry.runs
#print axioms handoff

end CVPRelease.RectKeep

