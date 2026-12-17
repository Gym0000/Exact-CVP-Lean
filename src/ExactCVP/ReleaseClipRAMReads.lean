import ExactCVP.ReleaseClipRAMSpace

/-! # Exact indirect read counts for one vector and for the entire table -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
variable {l k : ℕ} {Z : IntTable l n}

def isLoad : Option Chunks.Access → Bool
  | some (.read _ _) => true
  | _ => false

def reads (log : Log) := log.countP isLoad

theorem reads_append (a b : Log) : reads (a++b) = reads a + reads b :=
  List.countP_append ..

theorem reads_loop {f : Fin l → Log} {c : ℕ} (h : ∀ i, reads (f i) = c)
    (k : ℕ) (hk : k ≤ l) : reads (loopLog f k hk) = k*c := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [loopLog, reads_append, reads_append, reads_append, h, ih, Nat.succ_mul]
    change 0 + (c + (0 + k*c)) = _
    omega

theorem zero_reads (r n : ℕ) : reads (zeroLog r n) = 0 := by
  rw [zeroLog, reads_append, reads_loop (c := 0) (fun _ => rfl), Nat.mul_zero]
  rfl

theorem setup_reads (q m u : ℕ) : reads (setupLog q m u) = 0 := by
  rw [setupLog, reads_append, zero_reads, reads_append, powerLog, reads_append,
    reads_loop (c := 0) (fun _ => rfl), Nat.mul_zero]
  rfl

theorem score_reads (p q r : ℕ) (X : IntTable m n) (z : Spec.Coeff n) :
    reads (ScoreRAM.scoreLog p q r X 0 z) = m*(2*n+1) := by
  have row (i : Fin m) : reads (ScoreRAM.rowLog p q r X 0 z i) = 2*n+1 := by
    rw [ScoreRAM.rowLog, reads_append, reads_append, ScoreRAM.dotLog, reads_append,
      reads_loop (c := 2) (fun _ => rfl)]
    change 0 + (0 + n*2 + 1) = _
    omega
  rw [ScoreRAM.scoreLog, reads_append, ScoreRAM.coreLog, reads_append, reads_loop row]
  change 0 + (0 + m*(2*n+1)) = _
  omega

theorem apply_reads (p q r : ℕ) (X : IntTable m n) (z : Spec.Coeff n) (keep : Bool) :
    reads (applyLog p q r X z keep) = m*(2*n+1) := by
  have branch : reads (branchLog r n keep) = 0 := by
    cases keep
    · rw [branchLog, ite_eq_right (by decide), reads_append, zero_reads]
      rfl
    · rfl
  rw [applyLog, reads_append, score_reads, reads_append, branch]
  rfl

theorem clip_reads (p q r u : ℕ) (X : IntTable m n) (z : Spec.Coeff n) (keep : Bool) :
    reads (clipLog p q r u X z keep) = m*(2*n+1) := by
  rw [clipLog, reads_append, setup_reads, apply_reads, Nat.zero_add]

/-- Every loop body contains precisely one scalar scoring log. There
are no indirect loads in the setup, zeroing, counter or address blocks. -/
theorem batch_reads (p q r u : ℕ) (A : Spec.Basis m n) (X : IntTable m n) (Z : IntTable l n) :
    reads (batchLog p q r u A X Z) = l*(m*(2*n+1)) := by
  have row (i : Fin l) : reads (rowLog p q r u A X Z i) = m*(2*n+1) := by
    rw [rowLog, reads_append, apply_reads]
    exact Nat.zero_add _
  rw [batchLog, reads_append, setup_reads, reads_append, reads_loop row, Nat.zero_add]
  exact Nat.zero_add _

/-- Direct list interface, also when the list is empty or has duplicates. -/
theorem keep_run {xs : List (Spec.Coeff n)} (lay : BatchLayout W p q r m n xs.length)
    (h : BatchInput p q r u e X xs.get s) (scaled : Scaled A X e) (hx : FitsTable w X)
    (hz : ∀ v ∈ xs, Fits w v) (he : bits e ≤ w)
    (wide : batchWidth w m n u xs.length ≤ (W.env 0).width) :
    Runs W batchText s (batchBudget m n u xs.length) (batchWrites q r m n xs.length)
      (fun y => List.ofFn (Edge.tableView y r xs.length n) = Moves.keep A u xs ∧
        Initialized q m u e y ∧ TableAt y p X) ∧
    ∃ log, Observed batchText s log ∧ reads log = xs.length*(m*(2*n+1)) ∧
      log.length ≤ batchBudget m n u xs.length := by
  have fit : FitsTable w xs.get := fun i => hz _ (List.get_mem ..)
  obtain ⟨a, path, out⟩ := batch_exact lay h scaled hx fit he wide
  have eq := out.list
  rw [List.ofFn_get] at eq
  exact ⟨⟨a, _, path.steps, batch_rate .., ⟨eq, out.init, out.base.xs⟩, path.frame, path.writes⟩,
    _, path.accesses, batch_reads .., path.length.trans_le (batch_rate ..)⟩

#print axioms clip_reads
#print axioms reads_append
#print axioms reads_loop
#print axioms zero_reads
#print axioms setup_reads
#print axioms score_reads
#print axioms apply_reads
#print axioms batch_reads
#print axioms keep_run

end CVPRelease.ClipRAM
