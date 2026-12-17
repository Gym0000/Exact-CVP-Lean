import ExactCVP.ReleaseWinnerRAMUpdate

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

open Winners (Cell revise scan)
variable {c : Option (Cell u)}

/-! # Forward minimum selection over the exact input order -/

def upto (u j : ℕ) := (List.finRange u).take j

theorem upto_zero (u : ℕ) : upto u 0 = [] := by simp [upto]
theorem upto_full (u : ℕ) : upto u u = List.finRange u :=
  List.take_of_length_le (by simp)

theorem upto_step (i : Fin u) : upto u (i.val+1) = upto u i.val ++ [i] := by
  have h : i.val < (List.finRange u).length := by simp
  unfold upto
  rw [Distinct.take_step h]
  simp

/-- Only keys present somewhere in the input have a representation.
This includes zero stamps for rows not encountered yet during selection. -/
def Dictionary (B : Bases) (key : Fin u → ℕ) (score : Fin u → ℤ) (xs : List (Fin u))
    (m : Mem) : Prop :=
  ∀ r, Resident B score (key r) (scan key score xs (key r)) m

variable {xs : List (Fin u)}

theorem Dictionary.motion (lay : Layout W B u K) (h : Dictionary B key score xs m)
    (fr : SameOutside Radix.motion m v) : Dictionary B key score xs v :=
  fun r => Resident.low lay (h r) (fr.mono Finset.subset_union_left)

theorem Dictionary.advance (lay : Layout W B u K) (fit : Fits K w key score)
    (h : Dictionary B key score xs m) (fr : SameOutside (rowWrites B (key i)) m v)
    (installed : Resident B score (key i) (some (revise score i (scan key score xs (key i)))) v) :
    Dictionary B key score (xs ++ [i]) v := by
  intro r
  by_cases eq : key r = key i
  · rw [eq, Winners.scan_hit]
    exact installed
  · rw [Winners.scan_miss key score xs i _ eq]
    exact Resident.other lay (fit.keyLt i) (fit.keyLt r) eq fr (h r)

/-- Starting from just the stamps established by the first pass, physical
tables realize the fold after every visit, including the empty fold. -/
theorem select_run (lay : Layout W B u K) (fit : Fits K w key score) (hw : w ≤ W.width)
    (h : Input B key score m) (zero : ∀ i, m (B.last+key i) = 0) :
    Costed W select m (sweepTicks u 30) (Radix.motion ∪ (aux ∪ touched B key))
      (fun v => Input B key score v ∧ Dictionary B key score (List.finRange u) v) := by
  let I (j : ℕ) (s : Mem) := Input B key score s ∧ Dictionary B key score (upto u j) s
  have init : I 0 m := by
    refine ⟨h, ?_⟩
    rw [upto_zero]
    intro r
    exact ⟨zero r, trivial⟩
  have stable : ∀ j {s v}, SameOutside Radix.motion s v → I j s → I j v := by
    rintro j s v fr ⟨data, table⟩
    exact ⟨data.keep lay (fr.mono (motion_sub ..)), table.motion lay fr⟩
  have step : ∀ i : Fin u, ∀ s, s 20 = (i.val : ℤ) → s 23 = 1 → I i.val s →
      Costed W updateRow s 30 (aux ∪ touched B key) (I (i.val+1)) := by
    rintro i s idx one ⟨data, table⟩
    apply (update_row lay fit hw data idx one (table i)).mono (row_sub B key i) le_rfl
    intro v fr installed
    refine ⟨data.keep lay ((fr.mono (row_sub B key i)).mono (inner_sub (touched_sub B fit))), ?_⟩
    rw [upto_step]
    exact table.advance lay fit fr installed
  apply (sweep_run I lay.keys.room lay.keys.count h.args.rows
    (avoid_tables lay (touched_sub B fit)) init stable step).result
  rintro v _ ⟨data, table⟩
  exact ⟨data, by rwa [upto_full] at table⟩

/-- The final stamp cannot precede the ID being tested in the third pass. -/
theorem seen_after (key : Fin u → ℕ) (score : Fin u → ℤ) (i : Fin u)
    (j : ℕ) (hj : j ≤ u) (past : i.val < j) :
    ∃ d, scan key score (upto u j) (key i) = some d ∧ i.val ≤ d.last.val := by
  induction j with
  | zero => omega
  | succ j ih =>
    let r : Fin u := ⟨j, hj⟩
    rw [show j+1 = r.val+1 from rfl, upto_step]
    by_cases eq : key i = key r
    · rw [eq, Winners.scan_hit]
      refine ⟨_, rfl, ?_⟩
      have le : i.val ≤ r.val := Nat.le_of_lt_succ past
      cases scan key score (upto u r.val) (key r) <;> exact le
    · rw [Winners.scan_miss key score _ _ _ eq]
      have ne : i.val ≠ j := fun e => eq (congrArg key (Fin.ext e))
      exact ih (by omega) (by omega)

theorem seen (key : Fin u → ℕ) (score : Fin u → ℤ) (i : Fin u) :
    ∃ d, scan key score (List.finRange u) (key i) = some d ∧ i.val ≤ d.last.val := by
  simpa only [upto_full] using seen_after key score i u le_rfl i.isLt

/-- Direct physical lookup of each final cell, including the signed score. -/
theorem Dictionary.lookup (h : Dictionary B key score (List.finRange u) m) (i : Fin u) :
    ∃ d, scan key score (List.finRange u) (key i) = some d ∧ i.val ≤ d.last.val ∧
      m (B.last+key i) = (d.last.val : ℤ)+1 ∧
      m (B.winner+key i) = (d.winner.val : ℤ) ∧ m (B.best+key i) = score d.winner := by
  obtain ⟨d, hd, le⟩ := seen key score i
  have r := h i
  rw [hd] at r
  exact ⟨d, hd, le, r.last, r.pair⟩

#print axioms select_run
#print axioms seen
#print axioms Dictionary.lookup

end CVPRelease.WinnerRAM
