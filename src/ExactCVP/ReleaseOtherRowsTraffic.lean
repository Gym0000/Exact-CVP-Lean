import ExactCVP.ReleaseOtherRowsTargets

/-! # Exact numbers of indirect loads and stores in the observed execution -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open Edge (Log loopLog)
open Chunks (Access)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

def isLoad : Option Access → Bool
  | some (.read _ _) => true
  | some (.write _ _) => false
  | none => false

def isStore : Option Access → Bool
  | some (.write _ _) => true
  | some (.read _ _) => false
  | none => false

def Traffic (log : Log) (reads stores : ℕ) : Prop :=
  log.countP isLoad = reads ∧ log.countP isStore = stores

theorem Traffic.append {x y : Log} {a c d e : ℕ} (hx : Traffic x a c) (hy : Traffic y d e) :
    Traffic (x ++ y) (a+d) (c+e) := by
  simp only [Traffic, List.countP_append, hx.1, hx.2, hy.1, hy.2, and_self]

theorem Traffic.direct {x y : Log} {a c : ℕ} (hx : Traffic x 0 0) (hy : Traffic y a c) :
    Traffic (x ++ y) a c := by simpa only [zero_add] using hx.append hy

theorem Traffic.loop {f : Fin n → Log} {a c : ℕ} (hf : ∀ i, Traffic (f i) a c)
    (k : ℕ) (hk : k ≤ n) : Traffic (loopLog f k hk) (k*a) (k*c) := by
  induction k with
  | zero => rw [zero_mul, zero_mul]; exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [loopLog, Nat.succ_mul, Nat.succ_mul, Nat.add_comm (k*a), Nat.add_comm (k*c)]
    exact Traffic.direct ⟨rfl,rfl⟩ ((hf _).append (Traffic.direct ⟨rfl,rfl⟩ (ih _)))

theorem pass_traffic (p : Pass) (x y q : ℕ) (a c : Fin n → ℤ) :
    Traffic (p.schedule x y q a c) (n*2) n := by
  have col (j : Fin n) : Traffic (p.columnLog x y q a c j) 2 1 := ⟨rfl,rfl⟩
  simpa only [Pass.schedule, Nat.mul_one] using
    (Traffic.direct (x := [none]) ⟨rfl,rfl⟩ (Traffic.loop col n le_rfl))

theorem image_traffic (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (i : Fin v) : Traffic (imageLog b C Y h i) (m*(n*2)) m := by
  let x := lifted h (Y i)
  let q := b.out+i.val*m
  have cell (j : Fin m) :
      Traffic (MatVec.rowLog b.matrix b.work q 1 (Matrix.of C.matrix) x j) (n*2) 1 := by
    have term (k : Fin n) :
        Traffic (MatVec.reads (b.matrix+j.val*n) b.work (C.matrix j) x k) 2 0 := ⟨rfl,rfl⟩
    have dot : Traffic (MatVec.dotLog (b.matrix+j.val*n) b.work (C.matrix j) x) (n*2) 0 := by
      simpa only [MatVec.dotLog, Nat.mul_zero] using
        (Traffic.direct (x := [none,none,none]) ⟨rfl,rfl⟩ (Traffic.loop term n le_rfl))
    rw [MatVec.rowLog]
    exact Traffic.direct ⟨rfl,rfl⟩ (dot.append (d := 0) (e := 1) ⟨rfl,rfl⟩)
  have core := Traffic.loop cell m le_rfl
  rw [Nat.mul_one] at core
  rw [imageLog, MatVec.schedule]
  exact Traffic.direct ⟨rfl,rfl⟩ (Traffic.direct ⟨rfl,rfl⟩ core)

theorem row_traffic (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n)
    (h : Fin n → ℤ) (i : Fin v) :
    Traffic (rowLog b C Y h i) (n*2+(m*(n*2)+m*2)) (n+(m+m)) := by
  rw [rowLog, liftLog, correctLog]
  exact (Traffic.direct ⟨rfl,rfl⟩ (pass_traffic ..)).append
    ((image_traffic ..).append (pass_traffic ..))

/-- The matrix and the work vector are both read for every multiply.
Each output coordinate is written twice and read back once. -/
theorem traffic (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ) :
    Traffic (schedule b C Y h) (v*(2*n+m*(2*n+2))) (v*(n+2*m)) := by
  have step (j : Fin v) : Traffic (stepLog b C Y h j) (n*2+(m*(n*2)+m*2)) (n+(m+m)) :=
    Traffic.direct ⟨rfl,rfl⟩ (row_traffic ..)
  rw [show 2*n+m*(2*n+2) = n*2+(m*(n*2)+m*2) by ring, two_mul m]
  exact Traffic.direct ⟨rfl,rfl⟩ (Traffic.loop step v le_rfl)

#print axioms isLoad
#print axioms isStore
#print axioms traffic

end CVPRelease.OtherRows
