import ExactCVP.ReleaseScoreFoldABI

/-! # Symbolic physical boundary tests -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {d : ℕ}

/-- Missing candidates require no array layout and preserve every word
except the compiler control cell, including arbitrary old payloads. -/
theorem skip_missing (room : 256 < W.hi) (missing : s 215 = 0) :
    Runs W updateText s 3 {ctl} (fun y => y 216 = s 216 ∧ y 217 = s 217 ∧
      y 218 = s 218 ∧ y 214 = s 214 ∧ y 220 = s 220) ∧
    Observed updateText s [none,none,none] := by
  have path := absent_exact room missing
  exact ⟨path.runs ⟨path.frame 216 (by decide), path.frame 217 (by decide),
    path.frame 218 (by decide), path.frame 214 (by decide), path.frame 220 (by decide)⟩,
    path.accesses⟩

/-- The previous payload may have any sign or width. Even a candidate
strictly worse than zero is installed on the first hit. -/
theorem first_hit (h : Inputs W p q w B t s) (empty : s 216 = 0)
    (cand : Candidate W w (some z) s) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W updateText s (scoreTicks m n + 7) updateWrites (fun y =>
      y 216 = 1 ∧ y 217 = (z.1 : ℤ) ∧ y 218 = key B t z.2 ∧ readWinner n y = some z.2) := by
  obtain ⟨_, path, win⟩ := update_exact h (Winner.empty empty) cand wide
  rw [(update_counts m none z z).2.1] at path
  exact path.runs ⟨win.tag, (win.payload z rfl).1, (win.payload z rfl).2, win.read⟩

theorem retain (h : Inputs W p q w B t s) (old : Winner W w B t (some x) s)
    (cand : Candidate W w (some z) s) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (keep : Tiny.score B t x.2 ≤ Tiny.score B t z.2) :
    Runs W updateText s (scoreTicks m n + 6) updateWrites (fun y =>
      y 216 = 1 ∧ y 217 = s 217 ∧ y 218 = s 218 ∧ readWinner n y = some x.2) := by
  obtain ⟨_, path, win⟩ := update_exact h old cand wide
  rw [(update_counts m none x z).2.2] at path
  rw [advance, ite_eq_right (not_lt.mpr keep)] at win
  obtain ⟨ptr, val⟩ := win.payload x rfl
  exact path.runs ⟨win.tag, ptr.trans (old.payload x rfl).1.symm,
    val.trans (old.payload x rfl).2.symm, win.read⟩

theorem replace (h : Inputs W p q w B t s) (old : Winner W w B t (some x) s)
    (cand : Candidate W w (some z) s) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width)
    (lt : Tiny.score B t z.2 < Tiny.score B t x.2) :
    Runs W updateText s (scoreTicks m n + 6) updateWrites (fun y =>
      y 216 = 1 ∧ y 217 = s 214 ∧ y 218 = key B t z.2 ∧ y 218 < s 218 ∧
      readWinner n y = some z.2) := by
  obtain ⟨_, path, win⟩ := update_exact h old cand wide
  rw [(update_counts m none x z).2.2] at path
  rw [advance, ite_eq_left lt] at win
  obtain ⟨ptr, val⟩ := win.payload z rfl
  refine path.runs ⟨win.tag, ptr.trans (cand.payload z rfl).1.symm, val, ?_, win.read⟩
  rw [val, (old.payload x rfl).2]
  exact (score_lt_iff B t z.2 x.2).mpr lt

theorem no_rows {B : Basis 0 n} {t : Fin 0 → ℚ} (h : Inputs W p q w B t s)
    (old : Winner W w B t (some x) s) (cand : Candidate W w (some z) s)
    (wide : scoreWidth w 0 n + 1 ≤ (W.env 0).width) :
    Runs W updateText s 14 updateWrites (fun y =>
      y 216 = 1 ∧ y 217 = s 217 ∧ y 218 = s 218 ∧ readWinner n y = some x.2) :=
  by simpa [(score_rate 0 n).1] using retain h old cand wide (by simp [Tiny.score_eq, squared])

theorem no_columns {B : Basis m 0} {x z : Row 0} (h : Inputs W p q w B t s)
    (old : Winner W w B t (some x) s) (cand : Candidate W w (some z) s)
    (wide : scoreWidth w m 0 + 1 ≤ (W.env 0).width) :
    Runs W updateText s (m*17+14) updateWrites (fun y =>
      y 216 = 1 ∧ y 217 = s 217 ∧ y 218 = s 218 ∧ readWinner 0 y = some x.2) := by
  have eq : x.2 = z.2 := Subsingleton.elim ..
  have path := retain h old cand wide (by rw [eq])
  rw [(score_rate m 0).1] at path
  simpa using path

theorem empty_stream (h : Inputs W p q w B t s) (high : 258 ≤ d) (finish : d ≤ W.hi)
    (count : s 221 = 0) (addr : s 222 = (d : ℤ))
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W streamText s 5 clientWrites (fun y => y 216 = 0 ∧ readWinner n y = none ∧
      y 222 = (d : ℤ)) ∧ Observed streamText s [none,none,none,none,none] := by
  have ds : StreamAt W w s d ([] : List (Reply n)) := ⟨high, by simpa using finish, trivial⟩
  obtain ⟨_, path, win, last⟩ := stream_exact h ds (by simpa using count) addr wide
  exact ⟨path.runs ⟨win.tag, win.read, last.addr⟩, path.accesses⟩

theorem all_missing (k : ℕ) (h : Inputs W p q w B t s)
    (ds : StreamAt W w s d (List.replicate k (none : Reply n)))
    (count : s 221 = (k : ℤ)) (addr : s 222 = (d : ℤ))
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W streamText s (5+13*k) clientWrites (fun y =>
      y 216 = 0 ∧ readWinner n y = none ∧ y 222 = ((d+2*k : ℕ) : ℤ)) := by
  have nil : presentCount (List.replicate k (none : Reply n)) = 0 ∧
      bestRow B t (List.replicate k (none : Reply n)) = none := by
    clear ds count
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      rw [List.replicate_succ]
      exact ih
  obtain ⟨_, path, win, last⟩ := stream_exact h ds (by simpa using count) addr wide
  have ticks : streamTicks m (List.replicate k (none : Reply n)) = 5+13*k := by
    simp [streamTicks, loopTicks, nil.1, ← Nat.add_assoc]
  rw [ticks] at path
  rw [nil.2] at win
  rw [List.length_replicate] at last
  exact path.runs ⟨win.tag, win.read, last.addr⟩

#print axioms skip_missing
#print axioms first_hit
#print axioms retain
#print axioms replace
#print axioms no_rows
#print axioms no_columns
#print axioms empty_stream
#print axioms all_missing

end CVPRelease.ScoreFold
