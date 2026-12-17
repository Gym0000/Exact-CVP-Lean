import ExactCVP.ReleaseCorrInit
import ExactCVP.ReleaseCorrBatch
import ExactCVP.ReleaseCorrPassAccess
import ExactCVP.ReleaseCorrPassTests

/-!
# A placed, paid correction pass from the raw input

* `program e` consists of 58 instructions of `CorrInit.zeroProgram`, three
  additions, then all 173 instructions of `CorrBatch.program`. It falls
  through at e + 234. The proof of `zero_cursor` supplies the adapter's zero.
* `run_pass` takes the bundled `Entry`. The theorem `run_framed` below
  takes the ports and layout directly. Its intermediate states y and v are
  the two breakpoints, before and after the adapter. Only k varies.
* `prep_runs` is a Compose.Runs certificate. `Execution.visit_at` locates
  an occurrence from the original entry, including the load, invocation,
  conditional emit and protection of the completed output prefix.
* `Execution.gap_writes` characterizes actual writes below the arena.
  `Execution.isolated` rules out reads as well on unused words.
  `Execution.frontier_bounds` uses the ends of the actual input arrays.
* `Execution.uniform_time` works for any common input widths. The concrete
  specialization uses `rationalBits` and `CorrBatch.inputWidth`. The proof
  of `Bounds.loop_path` charges every physical round using `walk_bits`.
  The polynomial is expanded in `poly_eq`.
* `dirty_pass`, `empty_test`, `zero_columns_test`, `no_moves_test` and
  `mixed_test` supply physical test instances.
-/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State run space WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered (AtSteps memoryAddresses)
open RSA.RAM.Lib (PrefixIn WordsAt)
open Spec (Basis Coeff)
open CorrInit (Config)
open CorrBatch (Buffers Rows)

variable {m n a q k : ℕ} {p : Config} {B : Basis m n} {t : Fin m → ℚ}
  {us R : List (Coeff n)} {P : Program} {s y v z : State}

/-- Maximum magnitude width of a numerator or denominator of B or t. -/
def rationalBits (B : Basis m n) (t : Fin m → ℚ) : ℕ :=
  Finset.univ.sup fun i =>
    max (max (t i).num.natAbs.size (t i).den.size)
      (Finset.univ.sup fun j => max (B i j).num.natAbs.size (B i j).den.size)

theorem rationalBits_le {g : ℕ} :
    rationalBits B t ≤ g ↔ Correction.Words B t g := by
  simp only [rationalBits, Finset.sup_le_iff, Finset.mem_univ, forall_const,
    max_le_iff, Correction.Words]
  exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩,
    fun h i => ⟨h.2 i, h.1 i⟩⟩

theorem Execution.bank (r : Execution p B t us R a q P s y v z k) :
    AtSteps P (prepTicks n+k) s (fun u op =>
      ∀ i, 120 ≤ i → i ≤ 255 → i ∉ memoryAddresses u op) := by
  have := r.entry.raw.space.high
  have := r.entry.buffers.input
  have := r.entry.buffers.output
  exact fun j lt w hw on op get i _ _ =>
    r.isolated (i := i) (by omega) (by omega) (by omega) (.inl (by omega))
      (.inl (by omega)) j lt w hw on op get

/-- All observations are for the same run. The two time inequalities
split the price at the actual batch entry. The total uses the three
length factors once each. There is no initial cleanliness requirement.
A clean tail at any caller frontier beyond the inputs stays clean. -/
theorem run_framed (place : At P s.pc (program s.pc)) (live : s.halted = false)
    (raw : CorrInit.Raw p B t us s.mem)
    (src : s.mem 108 = ↑a) (rows : s.mem 109 = ↑R.length) (dst : s.mem 110 = ↑q)
    (buf : Buffers p.base a q R.length n) (roots : Rows s.mem a R) :
    let N := us.length+1
    let ys := CleanList.survivors B t us R p.cap
    let E := footprint p N n q (ys.length*n)
    let d := params p B t us R s.pc
    let A := pointerBits p m n R.length s.pc
    let g := rationalBits B t
    let b := CorrBatch.inputWidth R us
    let U := price m n g b A
    let total := (R.length+1)*(us.length+1)*(p.cap+1) * poly m n g b A
    ∃ y v z k, Execution p B t us R a q P s y v z k ∧
      run P (16*n+101) s = PMF.pure y ∧ y.pc = s.pc+58 ∧
      CorrInit.Installed p B t 0 us y.mem ∧ y.mem 11 = 0 ∧
      run P 3 y = PMF.pure v ∧ run P (16*n+104) s = PMF.pure v ∧ v.pc = s.pc+61 ∧
      CorrInit.Installed p B t 0 us v.mem ∧ CorrBatch.Args a R.length q v.mem ∧
      PrefixIn prepText s.mem (16*n+104) (prepWrites p N n) ∧
      run P k v = PMF.pure z ∧ run P (16*n+104+k) s = PMF.pure z ∧
      z.pc = s.pc+234 ∧ z.halted = false ∧ WellFormed z ∧
      z.mem 107 = ↑ys.length ∧ z.mem 106 = ↑(q+ys.length*n) ∧
      Rows z.mem q ys ∧ WordsAt z.mem q (CorrInit.moveWords ys) ∧
      z.mem 28 = ↑p.cap ∧ (∃ c, CorrInit.Installed p B t c us z.mem) ∧
      WritePrefix P s (16*n+104+k) E ∧ SameOutside E s.mem z.mem ∧
      PrefixBounds P s (16*n+104+k) (frontier p m n us.length)
        (max (prepTime p m n R.length s.pc) d.operandBound) ∧
      (∀ i, 257 ≤ i → i < p.base →
        (Written P s (16*n+104+k) i ↔ q ≤ i ∧ i < q+ys.length*n)) ∧
      k ≤ 7+R.length*(Correction.scans m n N p.cap+12+(16*n+22)) ∧
      v.time ≤ s.time + prepTime p m n R.length s.pc ∧
      z.time ≤ v.time + (7+R.length*(Correction.scans m n N p.cap+12+(16*n+22)))*U ∧
      z.time ≤ s.time + total ∧ z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) ∧
      ∀ j ≤ 16*n+104+k, ∀ w ∈ (run P j s).support,
        w.halted = false ∧ w.time ≤ s.time + total ∧ SameOutside E s.mem w.mem ∧
        Retained p m n N a q R.length ys.length s.mem w.mem ∧
        (∀ i, 120 ≤ i → i ≤ 255 → w.mem i = s.mem i) ∧
        Rows w.mem a R ∧ Rows w.mem p.moveBase us ∧
        WordsAt w.mem p.matrixBase (CorrInit.clearedMatrix B t) ∧
        WordsAt w.mem p.targetBase (CorrInit.clearedTarget B t) ∧
        ∀ F, frontier p m n us.length ≤ F → CleanTail F s.mem → CleanTail F w.mem := by
  intro N ys E d A g b U total
  obtain ⟨y, v, z, k, r⟩ := run_pass place live ⟨raw, ⟨src, rows, dst⟩, buf, roots⟩
  have words : Correction.Words B t g := rationalBits_le.mp le_rfl
  have pay : z.time ≤ s.time + total := r.uniform_time words le_rfl
  rw [← prep_ticks, ← CorrInit.zero_ticks]
  refine ⟨y, v, z, k, r, r.front.first.law, r.front.first.pc, r.front.first.output,
    r.front.cursor, r.front.span.run, r.front.law, r.front.pc, r.front.output.installed,
    r.front.output.args, r.prepPrefix, r.batch.law, r.law, r.pc, r.live, r.well,
    r.dense.1, r.dense.2.1, r.dense.2.2.1, r.dense.2.2.2, r.batch.ready.fuel,
    r.installed, r.writes, r.frame, r.frontier_bounds, fun _ lo hi => r.gap_writes lo hi,
    r.cost.2.1, r.cost.1, (r.separate words le_rfl).2, pay, r.peak, ?_⟩
  intro j le w hw
  have during := r.during le hw
  have keep := r.retained le hw
  obtain ⟨input, moves, matrix, target⟩ := r.sources le hw
  exact ⟨during.1, during.2.2.1.trans pay, r.writes.frame _ le w hw, keep,
    fun i lo hi => keep.bank i (by omega) (by omega), input, moves, matrix, target,
    fun F hi clean => r.clean_tail (by unfold frontier at hi; omega) clean le hw⟩

#print axioms CorrInit.zeroProgram
#print axioms adapterOps
#print axioms adapterText
#print axioms adapter
#print axioms prepText
#print axioms prepare
#print axioms CorrBatch.program
#print axioms program
#print axioms program_length
#print axioms program_clean
#print axioms prep_clean
#print axioms prepTime_eq
#print axioms poly_eq
#print axioms rationalBits_le
#print axioms Execution.time
#print axioms adapter_runs
#print axioms prep_runs
#print axioms run_pass
#print axioms run_framed
#print axioms Preparation.parts
#print axioms Execution.bank
#print axioms Execution.gap_writes
#print axioms Execution.frontier_bounds
#print axioms Execution.uniform_time
#print axioms Execution.steps
#print axioms Execution.visit_at
#print axioms Execution.output_width
#print axioms Execution.empty
#print axioms Execution.no_moves
#print axioms Execution.zero_cap
#print axioms dirty_pass
#print axioms empty_test
#print axioms zero_columns_test
#print axioms no_moves_test
#print axioms mixed_test

end CVPRelease.CorrPass
