import ExactCVP.ReleaseHotSetupFrame

/-! # A narrower physical write prefix for the unchanged target loop -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open WarmTargets

variable {W : Window} {s : Memory} {m n k b : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}

theorem row_step (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (hk : k < m) (h : Progress d b B t w (k+1) s) :
    Runs W row s (rowTicks n b) (trim (writes d.left d.right m)) (Progress d b B t w k) := by
  let i : Fin m := ⟨m-(k+1), by omega⟩
  let a := d.advance n i.val
  have step : m-k = i.val+1 := by dsimp [i]; omega
  have room : RowSpace W a n := place.rowSpace i
  have args : Regs s a n (k+1) := h.regs
  obtain ⟨x, j, steps, bound, ⟨mx, tx, ready⟩, fr, pre⟩ :=
    compute_runs room.tape.low room.matrix.low room.target.low room.tape.high
      room.matrix.high room.target.high wide (fields.matrix i) (fields.target i) args.toArgs
      args.matrix args.target (h.input.matrix i) h.input.tape (h.input.target i)
  have small : ExactRun W compute s x j (trim computing) :=
    restrict_direct ⟨steps, fr, pre⟩ compute_direct
  obtain ⟨z, stores, first, second, mz, tz, lz, rz, count⟩ := commit
    room.left.low room.right.low room.left.high room.right.high room.apartOut (hk.trans_le place.count)
    wide ((fr 204 (by rw [mem_computing, mem_folding]; omega)).trans args.left)
    ((fr 205 (by rw [mem_computing, mem_folding]; omega)).trans args.right)
    ((fr 207 (by rw [mem_computing, mem_folding]; omega)).trans args.count) ready
  have sub : computing ⊆ writes a.left a.right 1 := by
    intro r hr
    rw [mem_writes, mem_scratch]
    exact .inl (.inl hr)
  have path := (small.enlarge (trim_mono sub)).seq stores
  have rowFrame := path.frame.mono (trim_sub _)
  have next : Regs z (a.advance n 1) n k := by
    have lu := room.left.low
    have lv := room.right.low
    have keep (r : ℕ) (hr : r = 200 ∨ r = 201) : z r = s r :=
      rowFrame _ (by rw [mem_writes, mem_scratch, mem_computing, mem_folding]; omega)
    refine ⟨⟨(keep _ (by decide)).trans args.base, (keep _ (by decide)).trans args.len⟩,
      ?_, ?_, ?_, ?_, count⟩
    · simpa [Bases.advance] using mz.trans mx
    · simpa [Bases.advance] using tz.trans tx
    · simpa [Bases.advance] using lz
    · simpa [Bases.advance] using rz
  have now : Stored z d b B t w i := by
    obtain ⟨eq1, eq2⟩ := queries_row B t w i
    constructor
    · rw [eq1]; exact first
    · rw [eq2]; exact second
    · rw [eq1]; exact ready.leftBits
    · rw [eq2]; exact ready.rightBits
  have inc : writes a.left a.right 1 ⊆ writes d.left d.right m := row_subset d i
  have out := path.enlarge (trim_mono inc)
  refine ⟨z, _, out.steps, Nat.add_le_add_right bound 10,
    ⟨?_, h.input.keep place (rowFrame.mono inc), ?_⟩, out.frame, out.writes⟩
  · rw [step, ← advance_next]
    exact next
  · intro l hl
    by_cases eq : l = i
    · exact eq.symm ▸ now
    · have before : l.val < i.val := by
        have ne : l.val ≠ i.val := fun e => eq (Fin.ext e)
        omega
      exact (h.done l before).later place before rowFrame

/-- The precise frame is valid for every prefix of the two gcd loops as well
as the final failed row test. It imposes no bound on the frozen words. -/
theorem targets_runs (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (args : Regs s d n m) (src : Inputs s d B t w) :
    Runs W targets s (ticks m n b) (trim (writes d.left d.right m)) (Result d b B t w) := by
  have ctrl : ctl ∈ trim (writes d.left d.right m) := by
    simp [trim, mem_writes, mem_scratch, mem_computing, mem_folding, show ctl = 256 from rfl]
  have init : Progress d b B t w m s := by
    refine ⟨?_, src, fun _ e => False.elim (by omega)⟩
    rw [Nat.sub_self, advance_zero]
    exact args
  have loop : Runs W targets s (ticks m n b) (trim (writes d.left d.right m))
      (Progress d b B t w 0) :=
    Runs.countdown (r := ⟨207, by decide⟩) (I := Progress d b B t w)
      place.room ctrl place.count init (fun _ _ h => h.regs.count)
      (fun _ _ h => h.transfer place) (fun _ _ => row_step place wide fields)
  apply loop.result
  intro z _ h
  have done (i : Fin m) := h.done i i.isLt
  exact ⟨h.regs, h.input, fun i => (done i).left, fun i => (done i).right,
    fun i => (done i).leftBits, fun i => (done i).rightBits⟩

#print axioms row_step
#print axioms targets_runs
end CVPRelease.HotSetup
