import ExactCVP.ReleaseColumnRAMExecution

/-!
# Standalone transpose without supplied width or logical array data

The maximum below is only a price parameter. The machine consumes
the dimension registers, the base register and the signed source words.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

variable {m n p : ℕ} {v : Memory} {X : Split.IntTable m n} {t : Fin m → ℤ}

/-- Maximum magnitude width in the input region, zero for an empty block. -/
def dataWidth (v : ℕ → ℤ) (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (dataWidth v p i) (DenomRAM.addrLen (v (p+i)).natAbs)

theorem dataWidth_le {d w : ℕ} :
    dataWidth v p d ≤ w ↔ Edge.RegionFits v p d w := by
  induction d with
  | zero => simp [dataWidth, Edge.RegionFits]
  | succ d ih =>
    rw [dataWidth, max_le_iff, ih, DenomRAM.addrLen_eq]
    constructor
    · rintro ⟨prev, last⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact prev _ lt
      · exact last
    · intro h
      exact ⟨fun i hi => h i (by omega), h d (by omega)⟩

theorem Source.fit (src : Source p X t v) :
    let w := dataWidth v p (m*n+m)
    Edge.FitsTable w X ∧ Edge.Fits w t := by
  intro w
  have fit : Edge.RegionFits v p (m*n+m) w := dataWidth_le.mp le_rfl
  constructor
  · intro i j
    rw [← src.matrix i j, Nat.add_assoc]
    exact fit _ ((Edge.flat_bound i j).trans_le (Nat.le_add_right ..))
  · intro i
    rw [← src.target i, Nat.add_assoc]
    exact fit _ (Nat.add_lt_add_left i.isLt _)

/-- Charge the exact instruction count at any caller location. The formula
includes the bit lengths of the rank and of relocated jump addresses. -/
def transposeFee (pc p m n w : ℕ) :=
  let A := DenomRAM.addrLen (max (p+(m*n+m)+(m*n+m)) (pc+33))
  let U := max w (DenomRAM.addrLen n) + A + 3
  (1+3*A+U*U) * (12*(m*n)+8*m+15)

theorem transposeFee_eq (pc p m n w : ℕ) :
    (cacheWindow p m n w).unit (pc+33) * (12*(m*n)+8*m+15) = transposeFee pc p m n w := by
  rw [transposeFee, DenomRAM.addrLen_eq, Window.unit, price, pow_two]
  rfl

/-- No bound on the input integers or the old destination. -/
theorem transpose_release (high : 257 < p) (src : Source p X t v) :
    let l := m*n+m
    let q := p+l
    let w := dataWidth v p l
    let V := cacheWindow p m n w
    let k := 12*(m*n)+8*m+15
    Runs V transposeText v k (transposeWrites q l) (Cached p q X t) ∧
    PrefixIn transposeText v k (transposeWrites q l) ∧
    ∀ (P : Program) (x : State), x.mem = v → x.halted = false →
      At P x.pc (transposeCode x.pc) →
      ∃ z, Execution V P x z transposeText k (transposeWrites q l) ∧
        run P k x = PMF.pure z ∧ z.pc = x.pc+33 ∧ z.halted = false ∧
        SameOutside (transposeWrites q l) v z.mem ∧ Cached p q X t z.mem ∧
        z.time ≤ x.time + transposeFee x.pc p m n w ∧
        ∀ fuel, run P (k+fuel) x = run P fuel z := by
  intro l q w V k
  obtain ⟨mat, rhs⟩ := src.fit
  have clk : transposeTicks m n = k := transpose_ticks m n
  rw [← clk]
  obtain ⟨u, path, out⟩ := transpose_trace (cache_layout high m n w) src
    (fun i j => (mat i j).trans (le_max_left ..)) (fun i => (rhs i).trans (le_max_left ..))
  refine ⟨path.toExactRun.runs out, path.writes, ?_⟩
  intro P x mem live here
  have current : Trace V transposeText x.mem u (transposeTicks m n) (transposeWrites q l) := by
    rw [mem]; exact path
  obtain ⟨z, eq, exec⟩ := current.placed live here
  refine ⟨z, exec, exec.law, exec.pc, exec.live, by rw [eq]; exact path.frame,
    eq.symm ▸ out, ?_, exec.resume⟩
  rw [← transposeFee_eq, ← transpose_ticks]
  exact exec.time

theorem transpose_from_memory (high : 257 < p) (args : Args p m n v) :
    let l := m*n+m
    let q := p+l
    let X := Edge.tableView v p m n
    let t := Edge.rowView v (p+m*n) m
    Runs (cacheWindow p m n (dataWidth v p l)) transposeText v
      (12*(m*n)+8*m+15) (transposeWrites q l) (Cached p q X t) := by
  intro l q X t
  have src : Source p X t v := ⟨args, fun _ _ => rfl, fun _ => rfl⟩
  exact (transpose_release high src).1

#print axioms dataWidth
#print axioms transposeFee
#print axioms transpose_release
#print axioms transpose_from_memory
end CVPRelease.ColumnRAM
