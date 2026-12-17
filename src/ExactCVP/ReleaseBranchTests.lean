import ExactCVP.ReleaseBranchCompare

/-! # Computing and testing all five lower bounds -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

variable {W : Window} {m : Memory} {n : ℕ} {c : Schedule}

structure Limits (n : ℕ) (m : Memory) : Prop where
  start : m 30 = 1
  rank : m 40 = 4
  log : m 41 = 28
  padding : m 42 = 8
  cold : m 43 = ((8 * (height n + 1) : ℕ) : ℤ)
  cutoff : m 44 = (((2 * height n + 1) * height n + 4 : ℕ) : ℤ)

def limitWrites : Finset ℕ := {30, 40, 41, 42, 43, 44}

theorem limit_subset : limitWrites ⊆ writes := by
  intro i hi
  simp only [limitWrites, writes, Finset.mem_union, mem_rg, Finset.mem_insert,
    Finset.mem_singleton] at *
  omega

/-- Compute eight times the successor of the height, then double the
height, add one, multiply by the height and add four. -/
theorem limits_run (room : 256 < W.hi) (wide : 8*n.size + 21 ≤ (W.env 0).width)
    (hj : m 33 = (height n : ℤ)) :
    Runs W (block limitOps) m 10 limitWrites (Limits n) := by
  have one : bits (1 : ℤ) ≤ 4*n.size + 9 :=
    (show bits (1 : ℤ) ≤ 1 by decide).trans (by omega)
  have four : bits (4 : ℤ) ≤ (W.env 0).width :=
    (show bits (4 : ℤ) ≤ 3 by decide).trans (by omega)
  have eight : bits (8 : ℤ) ≤ (W.env 0).width :=
    (show bits (8 : ℤ) ≤ 4 by decide).trans (by omega)
  have lit : bits (28 : ℤ) ≤ (W.env 0).width :=
    (show bits (28 : ℤ) ≤ 5 by decide).trans (by omega)
  have fit := height_bits n
  have inc := bits_add_bound (height n) 1 (L := 4*n.size + 9) fit one
  have dbl := bits_add_bound (height n) (height n) (L := 4*n.size + 9) fit fit
  have succ := bits_add_bound _ 1 dbl (one.trans (Nat.le_succ _))
  have product := bits_mul_bound ((height n : ℤ) + height n + 1) (height n)
  rw [Setup.bits_nat] at product
  refine Runs.block limitOps ?_ ?_ ?_
  · simp [limitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, hj, four, eight, lit,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [limitOps, writesIn, Named.Op.lower, Op.writeAddress, limitWrites]
  · constructor <;> simp [limitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      hj, two_mul]

theorem Values.frame {u : Memory} {E : Finset ℕ} (h : Values c n m)
    (fr : SameOutside E m u) (away : ∀ i, 31 ≤ i → i ≤ 37 → i ∉ E) :
    Values c n u :=
  ⟨(fr 31 (away 31 le_rfl (by decide))).trans h.log,
   (fr 32 (away 32 (by decide) (by decide))).trans h.padding,
   (fr 33 (away 33 (by decide) (by decide))).trans h.level,
   (fr 34 (away 34 (by decide) (by decide))).trans h.hotSize,
   (fr 35 (away 35 (by decide) (by decide))).trans h.labelCount,
   (fr 36 (away 36 (by decide) (by decide))).trans h.coldSize,
   (fr 37 (away 37 (by decide) le_rfl)).trans h.blockSize⟩

/-- All five comparisons are executed, including on inputs which have
already failed an earlier one. Each succeeds exactly on a weak inequality. -/
theorem checks_run (room : 256 < W.hi) (wide : 8*n.size + 22 ≤ (W.env 0).width)
    (rank : m 200 = (n : ℤ)) (v : Values c n m) (l : Limits n m) :
    Runs W checks m 20 checkWrites (fun u => u 30 = ((Regime.main c n).toNat : ℤ)) := by
  let w := 8*n.size + 21
  have avail : w+1 ≤ (W.env 0).width := wide
  have small : 5 ≤ w := by unfold w; omega
  have wn : n.size ≤ w := by unfold w; omega
  have wl : (logarithm n).size ≤ w := (log_bits n).trans (by unfold w; omega)
  have wp := (Nat.size_le_size (pad_le n)).trans wn
  have wc := (Nat.size_le_size (cold_le c n)).trans wn
  have need : (8 * (height n + 1)).size ≤ w :=
    (cold_limit_bits n).trans (by unfold w; omega)
  have four := (show (4 : ℕ).size ≤ 5 by decide).trans small
  have minLog := (show (28 : ℕ).size ≤ 5 by decide).trans small
  have eight := (show (8 : ℕ).size ≤ 5 by decide).trans small
  apply (requireLE_run (a := r[40]) (b := r[200]) (v := true)
    room avail four wn l.rank rank l.start).seq_same (j := 16)
  intro a fa ha
  apply (requireLE_run (a := r[41]) (b := r[31]) room avail minLog wl
    ((fa 41 (by decide)).trans l.log) ((fa 31 (by decide)).trans v.log) ha).seq_same (j := 12)
  intro b fb hb
  have ab := fa.trans fb
  apply (requireLE_run (a := r[42]) (b := r[32]) room avail eight wp
    ((ab 42 (by decide)).trans l.padding)
    ((ab 32 (by decide)).trans v.padding) hb).seq_same (j := 8)
  intro d fd hd
  have abd := ab.trans fd
  apply (requireLE_run (a := r[43]) (b := r[36]) room avail need wc
    ((abd 43 (by decide)).trans l.cold)
    ((abd 36 (by decide)).trans v.coldSize) hd).seq_same (j := 4)
  intro e fe he
  have all := abd.trans fe
  exact requireLE_run (a := r[44]) (b := r[32]) room avail (cutoff_bits n) wp
    ((all 44 (by decide)).trans l.cutoff) ((all 32 (by decide)).trans v.padding) he

theorem decision_run (room : 256 < W.hi) (wide : 8*n.size + 22 ≤ (W.env 0).width)
    (rank : m 200 = (n : ℤ)) (v : Values c n m) :
    Runs W (.seq (block limitOps) checks) m 30 writes (Result c n) := by
  have h := (limits_run room (by omega : 8*n.size + 21 ≤ (W.env 0).width) v.level).seq
    (F := checkWrites) (j := 20) (next := Result c n) (t₂ := checks) (by
      intro u fr hu
      have vs := v.frame fr (by
        intro i lo hi
        simp only [limitWrites, Finset.mem_insert, Finset.mem_singleton]
        omega)
      have r := (fr 200 (by decide)).trans rank
      apply (checks_run room wide r vs hu).result
      intro z fz hz
      refine ⟨hz, fun _ => vs.frame fz ?_⟩
      intro i lo hi
      simp only [checkWrites, Finset.mem_insert, Finset.mem_singleton]
      omega)
  exact h.mono (Finset.union_subset limit_subset check_subset) le_rfl (fun _ _ hu => hu)

#print axioms decision_run

end CVPRelease.Branch
