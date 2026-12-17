import ExactCVP.ReleasePickScanRead

/-!
# Stopping at the first failure

The proof indexes the invariant by the remaining number of visits. The
machine only knows the remaining array length, which it clears on failure.
-/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

variable {m b H k j : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem Cursor.transfer (c : Cursor b p k j u) : Cursor b p k j (u.update ctl 1) := by
  have f := SameOutside.update_singleton u ctl 1
  exact ⟨(f 20 (by decide)).trans c.index, (f 21 (by decide)).trans c.left,
    (f 22 (by decide)).trans c.bound, (f 23 (by decide)).trans c.one⟩

theorem pass_run (room : 256 < W.hi) (lim : m ≤ W.hi) (hk : k < m)
    (c : Cursor b p k (m-k) u) (wd : bits (u 28) ≤ (W.env 0).width) (pass : u 28 ≤ 0) :
    Runs W branch u 5 scanWrites (Cursor b p (k+1) (m-(k+1))) := by
  have move : Runs W (block advanceOps) u 2 scanWrites (Cursor b p (k+1) (m-(k+1))) := by
    refine Runs.block advanceOps ?_ ?_ ⟨?_, ?_, ?_, ?_⟩
    · have idx := CenterRAM.addrWord (hk.le.trans lim)
      have left := CenterRAM.addrWord ((Nat.sub_le m k).trans lim)
      have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
      simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, c.index, c.left, c.one]
      omega
    · simp [advanceOps, writesIn, Named.Op.lower, writeAddress, mem_scan]
    all_goals
      simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
        c.index, c.left, c.one, c.bound]
    omega
  obtain ⟨v, fuel, path, ticks, out, fr, pre⟩ := move
  have tr : Build.Trace W scanWrites (block advanceOps) u v fuel := ⟨path, fr, pre⟩
  have taken := tr.ifNonpos (r := r[28]) (a := .atom (.const r[21] 0))
    (not_lt.mpr pass) room wd (by decide)
  exact ⟨_, _, taken.steps, by omega, out.transfer, taken.frame, taken.writes⟩

theorem fail_run (room : 256 < W.hi) (c : Cursor b p k j u)
    (wd : bits (u 28) ≤ (W.env 0).width) (fail : 0 < u 28) :
    Runs W branch u 5 scanWrites (Cursor b p k 0) := by
  have stop := Build.const_run (m := u) r[21] 0 room (E := scanWrites)
    (by decide) (Nat.zero_le _)
  have tr := stop.ifPos (r := r[28]) (b := block advanceOps) fail room wd
  refine ⟨_, _, tr.steps, by decide, ?_, tr.frame, tr.writes⟩
  change Cursor b p k 0 (u.update 21 0)
  constructor <;> simp [Finsupp.update_apply, c.index, c.one, c.bound]

/-- For a positive remaining visit count the next index is strictly
inside the view. At zero visits we already have the final answer. -/
def Position (b : ℕ) (p : Fraction) (cut : Fin (m+1)) (t : ℕ) (u : Memory) : Prop :=
  if t = 0 then Cursor b p cut.val 0 u
  else ∃ k, k+t = Pick.visits cut ∧ Cursor b p k (m-k) u

variable {cut : Fin (m+1)} {t : ℕ}

theorem Position.start (c : Cursor b p 0 m u) :
    Position b p cut (Pick.visits cut) u := by
  unfold Position
  split
  · have : m = 0 := by unfold Pick.visits at *; omega
    rw [show cut.val = 0 by omega]
    rwa [this] at c
  · exact ⟨0, Nat.zero_add _, c⟩

theorem Position.transfer (h : Position b p cut t u) : Position b p cut t (u.update ctl 1) := by
  unfold Position at *
  split at h <;> rename_i ht
  · rw [ite_eq_left ht]
    exact h.transfer
  · rw [ite_eq_right ht]
    obtain ⟨k, hk, c⟩ := h
    exact ⟨k, hk, c.transfer⟩

theorem Position.guard (lim : m ≤ W.hi) (h : Position b p cut t u) :
    (0 < u 21 ↔ t ≠ 0) ∧ bits (u 21) ≤ (W.env 0).width := by
  unfold Position at h
  split at h
  · rw [h.left]
    exact ⟨by omega, Nat.zero_le _⟩
  · obtain ⟨k, hk, c⟩ := h
    unfold Pick.visits at hk
    rw [c.left]
    exact ⟨by omega, address_word ((Nat.sub_le ..).trans lim)⟩

theorem branch_run (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (r : Fin m) (atStep : r.val+(t+1) = Pick.visits (Pick.scan xs b s))
    (c : Cursor b p r.val (m-r.val) u) (eq : u 28 = difference b p (a r)) :
    Runs W branch u 5 scanWrites (Position b p (Pick.scan xs b s) t) := by
  have wd : bits (u 28) ≤ (W.env 0).width := by
    rw [eq]
    exact (cross_sizes fit r).2.2.trans l.word
  obtain ⟨bound, pass, fail⟩ := scan_spec hx hs b
  unfold Pick.visits at atStep
  by_cases early : r.val < (Pick.scan xs b s).val
  · apply (pass_run l.room l.len r.isLt c wd (eq.trans_le (pass r early))).result
    intro v _ out
    unfold Position Pick.visits
    split
    · rwa [show (Pick.scan xs b s).val = r.val+1 by omega,
        ← show m-(r.val+1) = 0 by omega]
    · exact ⟨r.val+1, by omega, out⟩
  · have same : (Pick.scan xs b s).val = r.val := by omega
    have bad : 0 < u 28 := by
      rw [eq, show r = ⟨(Pick.scan xs b s).val, by omega⟩ from Fin.ext same.symm]
      exact fail _
    apply (fail_run l.room c wd bad).result
    intro v _ out
    rwa [Position, ite_eq_left (show t = 0 by omega), same]

theorem body_run (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p u) (pos : Position b p (Pick.scan xs b s) (t+1) u) :
    Runs W body u (4+(5+5)) scanWrites (Position b p (Pick.scan xs b s) t) := by
  rw [Position, ite_eq_right (Nat.succ_ne_zero _)] at pos
  obtain ⟨k, hk, c⟩ := pos
  let r : Fin m := ⟨k, by unfold Pick.visits at hk; omega⟩
  apply (address_run l h r c).seq_same
  rintro v fr ⟨cv, pn, pd⟩
  apply (test_run l (h.frame sep fr) fit sep r cv pn pd).seq_same
  rintro y _ ⟨cy, test⟩
  exact branch_run l fit hx hs r hk cy test

theorem loop_run (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p u) (c : Cursor b p 0 m u) :
    Runs W loop u (Pick.visits (Pick.scan xs b s)*(4+(5+5)+3)+3) scanWrites
      (Cursor b p (Pick.scan xs b s).val 0) := by
  have keep (v : Memory) : SameOutside scanWrites v (v.update ctl 1) :=
    (SameOutside.refl _ v).update (by decide) _
  apply Runs.whilePos (I := fun j v => Input a d b p v ∧ Position b p (Pick.scan xs b s) j v)
    l.room (by decide) ⟨h, Position.start c⟩
  · exact fun _ _ inv => inv.2.guard l.len
  · intro j v inv
    exact (body_run l fit sep hx hs inv.1 inv.2).result fun y fr out =>
      ⟨inv.1.frame sep (fr.trans (keep y)), out.transfer⟩
  · intro v inv
    exact inv.2.transfer

/-- The physical scan returns the exact value of Pick.scan, preserving
all its inputs, even with arbitrary previous contents of the write set. -/
theorem scan_run (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p u) :
    Runs W scan u (scanTicks (Pick.visits (Pick.scan xs b s))) scanWrites
      (fun v => v 20 = ((Pick.scan xs b s).val : ℤ) ∧ v 21 = 0 ∧ Input a d b p v) := by
  unfold scanTicks
  apply (start_run l h fit).seq_same
  intro v fr c
  have hv := h.frame sep fr
  exact (loop_run l fit sep hx hs hv c).result fun _ f out =>
    ⟨out.index, out.left, hv.frame sep f⟩

#print axioms branch_run
#print axioms loop_run
#print axioms scan_run

end CVPRelease.PickScan
