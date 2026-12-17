import ExactCVP.ReleaseScoreFoldLoop

/-! # Chronological results at the live return point -/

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
variable {d : ℕ} {xs : List (Reply n)} {P : Program} {v : State}

theorem stream_count (m : ℕ) (xs : List (Reply n)) :
    streamTicks m xs =
      5 + 13*xs.length + (scoreTicks m n + 2)*((replies xs).filterMap id).length +
        (if 0 < ((replies xs).filterMap id).length then 1 else 0) := by
  rw [← presentCount_eq]
  simp [streamTicks, loopTicks, ← Nat.add_assoc]

/-- The winning occurrence includes its actual pointer, its integer key,
and the original resident row. Every earlier occurrence scores strictly
worse, even if some later occurrences repeat the winner. -/
def FirstRead (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) (s y : Memory) : Prop :=
  (y 216 = 0 ∧ ∀ x, some x ∉ xs) ∨
    ∃ x : Row n, First B t xs (some x) ∧ y 216 = 1 ∧ y 217 = (x.1 : ℤ) ∧
      y 218 = key B t x.2 ∧ RowAt s x.1 x.2 ∧ RowAt y x.1 x.2 ∧
      (y 218 : ℚ) = (denominator B t : ℚ)^2 * Tiny.score B t x.2

theorem first_read (win : Winner W w B t a y) (first : First B t xs a)
    (fr : SameOutside clientWrites s y) : FirstRead B t xs s y := by
  cases a with
  | none => exact .inl ⟨win.tag, first⟩
  | some x =>
    obtain ⟨ptr, val⟩ := win.payload x rfl
    have loc := (win.valid x rfl).1
    refine .inr ⟨x, first, win.tag, ptr, val, ?_, loc.data, win.scaled rfl⟩
    intro i
    exact (high_frame fr _ (loc.high.trans (Nat.le_add_right ..))).symm.trans (loc.data i)

structure Folded (W : Window) (p q d w : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (xs : List (Reply n)) (s y : Memory) : Prop where
  winner : Winner W w B t (bestRow B t xs) y
  cursor : Cursor (d+2*xs.length) 0 y
  first : FirstRead B t xs s y
  pick : readWinner n y = Tiny.pick B t ((replies xs).filterMap id)
  choose : readWinner n y = DenseCoeff.choose B t (replies xs)
  input : Inputs W p q w B t y
  descriptors : StreamAt W w y d xs
  frame : SameOutside clientWrites s y
  unchanged : ∀ i, 258 ≤ i → y i = s i

theorem folded (h : Inputs W p q w B t s) (ds : StreamAt W w s d xs)
    (fr : SameOutside clientWrites s y) (win : Winner W w B t (bestRow B t xs) y)
    (last : Cursor (d+2*xs.length) 0 y) : Folded W p q d w B t xs s y := by
  have first := first_best B t xs
  obtain ⟨pick, choose⟩ := win.chronological first
  exact ⟨win, last, first_read win first fr, pick, choose, h.keep fr, ds.keep fr, fr, high_frame fr⟩

/-- One fixed text independent of the dimensions, the flags, the pointers,
the number of replies, and the position of the first minimum. -/
theorem stream_contract (h : Inputs W p q w B t s) (ds : StreamAt W w s d xs)
    (count : s 221 = (xs.length : ℤ)) (addr : s 222 = (d : ℤ))
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W streamText s (streamTicks m xs) clientWrites (Folded W p q d w B t xs s) ∧
    PrefixIn streamText s (streamTicks m xs) clientWrites ∧
    Observed streamText s (streamLog p q d B t xs) ∧
    stores (streamLog p q d B t xs) = [] := by
  obtain ⟨_, path, win, last⟩ := stream_exact h ds count addr wide
  exact ⟨path.runs (folded h ds path.frame win last), path.writes, path.accesses, stream_no_stores ..⟩

theorem stream_placed (h : Inputs (window H w m n) p q w B t v.mem)
    (ds : StreamAt (window H w m n) w v.mem d xs)
    (count : v.mem 221 = (xs.length : ℤ)) (addr : v.mem 222 = (d : ℤ))
    (live : v.halted = false) (code : At P v.pc (streamProgram v.pc)) (limit : v.pc+63 ≤ L) :
    ∃ b, Paid H L w m n P v b 63 (streamTicks m xs) clientWrites (streamLog p q d B t xs) ∧
      Folded (window H w m n) p q d w B t xs v.mem b.mem := by
  obtain ⟨_, path, win, last⟩ := stream_exact h ds count addr (window_fits ..)
  exact pay (post := Folded (window H w m n) p q d w B t xs v.mem) path (stream_no_stores ..)
    (folded h ds path.frame win last) live code limit

/-- Attach only the present addresses from the physical descriptors
to a list of ordinary optional coefficient vectors. -/
def attach (s : Memory) (d : ℕ) : List (Option (Coeff n)) → List (Reply n)
  | [] => []
  | none :: rs => none :: attach s (d+2) rs
  | some z :: rs => some ((s (d+1)).toNat, z) :: attach s (d+2) rs

theorem replies_attach (s : Memory) (d : ℕ) (rs : List (Option (Coeff n))) :
    replies (attach s d rs) = rs := by
  induction rs generalizing d with
  | nil => rfl
  | cons c rs ih =>
    cases c <;> simp [attach, replies, value, show ∀ d, (attach s d rs).map value = rs from ih]

/-- A list-facing statement with no pointer metadata in the mathematical
answer. The descriptors need only witness the actual present rows. -/
theorem chronological (rs : List (Option (Coeff n))) (h : Inputs W p q w B t s)
    (ds : StreamAt W w s d (attach s d rs)) (count : s 221 = (rs.length : ℤ))
    (addr : s 222 = (d : ℤ)) (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    Runs W streamText s
      (5 + 13*rs.length + (scoreTicks m n + 2)*(rs.filterMap id).length +
        (if 0 < (rs.filterMap id).length then 1 else 0)) clientWrites (fun y =>
      readWinner n y = Tiny.pick B t (rs.filterMap id) ∧
      readWinner n y = DenseCoeff.choose B t rs ∧
      FirstRead B t (attach s d rs) s y ∧ SameOutside clientWrites s y) := by
  have eq := replies_attach s d rs
  have len : (attach s d rs).length = rs.length := by
    simpa only [replies, List.length_map] using congrArg List.length eq
  obtain ⟨y, path, win, last⟩ := stream_exact h ds (by rw [len]; exact count) addr wide
  have done := folded h ds path.frame win last
  have ticks := stream_count m (attach s d rs)
  rw [eq, len] at ticks
  rw [← ticks]
  exact path.runs ⟨by rw [done.pick, eq], by rw [done.choose, eq], done.first, path.frame⟩

#print axioms stream_count
#print axioms first_read
#print axioms folded
#print axioms replies_attach
#print axioms stream_contract
#print axioms stream_placed
#print axioms chronological

end CVPRelease.ScoreFold
