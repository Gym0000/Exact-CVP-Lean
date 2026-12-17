import ExactCVP.ReleaseCorrPassPrepare

/-! # Execution of the linked host image, with both breakpoints -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State run space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered (AtSteps)
open LinftySVP.Layered.Main.Impl.Kit (Span)
open RSA.RAM.Lib (PrefixIn WordsAt)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config Installed)
open CorrBatch (Rows)

variable {m n a q k : ℕ} {p : Config} {B : Basis m n}
  {t : Fin m → ℚ} {us R : List (Coeff n)} {P : Program} {s y v z : State}

/-- The batch and caller are at offsets 61 and 81 of the full image. -/
def params (p : Config) (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (e : ℕ) : CorrBatch.Params m n :=
  CorrBatch.params B t us (p.layout (count us) n) p.base (p.cp (count us) n) (p.up n)
    p.cap R (e+61)

def prepTime (p : Config) (m n N e : ℕ) :=
  (prepWindow p m N).unit (e+61) * (16*n+104)

theorem prepTime_eq (p : Config) (m n N e : ℕ) :
    prepTime p m n N e =
      CorrInit.fee (max (p.window m).hi (e+61)).size N.size (16*n+104) := rfl

namespace Preparation

variable (f : Preparation p B t us R a q P s y v)
include f

theorem law : run P (prepTicks n) s = PMF.pure v :=
  (f.first.resume 3).trans f.span.run

theorem whole (live : s.halted = false) (place : At P s.pc (prepare s.pc)) :
    Span (prepWindow p m R.length) (s.pc+61) P s v (prepTicks n) := by
  rw [prepare_eq] at place
  obtain ⟨w, _, _, _, spans⟩ := f.path.steps s rfl
  have span := spans P live place (s.pc+61) (by rw [prep_size])
  have eq := Correction.pure_eq (span.run.symm.trans f.law)
  exact eq ▸ span

theorem parts :
    y.time ≤ s.time + CorrInit.fee (CorrInit.initBits p m s.pc+6) 0 (16*n+101) ∧
    v.time ≤ y.time + (prepWindow p m R.length).unit (s.pc+61)*3 :=
  ⟨CorrInit.zero_time f.first, f.span.time⟩

end Preparation

/-- All three intervals are placed in the same host. The last index counts
only the batch ticks. Preparation always takes exactly 16*n + 104 ticks. -/
structure Execution (p : Config) (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (a q : ℕ) (P : Program) (s y v z : State) (k : ℕ) : Prop where
  entry : Entry p B t us R a q s.mem
  liveIn : s.halted = false
  code : At P s.pc (program s.pc)
  front : Preparation p B t us R a q P s y v
  batch : CorrBatch.Execution (params p B t us R s.pc) P a q R v z k

/-- No pre-installed descriptor and no hypothesis on old scratch, clocks or peak. -/
theorem run_pass (place : At P s.pc (program s.pc)) (live : s.halted = false)
    (h : Entry p B t us R a q s.mem) :
    ∃ y v z k, Execution p B t us R a q P s y v z k := by
  obtain ⟨y, v, f⟩ := prep_placed h live place.left
  have site := place.right
  rw [prep_length, ← f.pc] at site
  have inst := f.output.installed
  obtain ⟨k, z, batch⟩ := CorrBatch.run_batch site f.live inst.ready inst.space.high
    inst.room inst.cap f.output.args h.buffers f.output.roots
  rw [f.pc] at batch
  exact ⟨y, v, z, k, h, live, place, f, batch⟩

namespace Execution

variable (r : Execution p B t us R a q P s y v z k)
include r

theorem prepSpan : Span (prepWindow p m R.length) (s.pc+61) P s v (prepTicks n) :=
  r.front.whole r.liveIn r.code.left

theorem prepPrefix :
    PrefixIn prepText s.mem (prepTicks n) (prepWrites p (count us) n) :=
  r.front.path.writes

theorem prepWrites_host : WritePrefix P s (prepTicks n) (prepWrites p (count us) n) :=
  r.prepPrefix P s rfl r.liveIn (by rw [← prepare_eq]; exact r.code.left)

theorem resume (j : ℕ) : run P (prepTicks n+j) s = run P j v :=
  Input.continue_run r.front.law j

theorem law : run P (prepTicks n+k) s = PMF.pure z := (r.resume k).trans r.batch.law

theorem pc : z.pc = s.pc+234 := by rw [r.batch.pc, r.front.pc]

theorem live : z.halted = false := r.batch.live

theorem well : WellFormed z := r.batch.well

theorem peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  have fetch : P[s.pc]? = some (.const 8 0) := r.code.left.left 0
    (by rw [CorrInit.zero_length]; decide)
  exact (Correction.peak_of_first r.law (by rw [prep_ticks]; omega) r.liveIn fetch
    (by simp) (by simp)).2

theorem supported : z ∈ (run P (prepTicks n+k) s).support := by rw [r.law]; simp

/-- Original, signed and ordered, with all multiplicities. -/
theorem dense :
    let ys := CleanList.survivors B t us R p.cap
    z.mem 107 = ↑ys.length ∧ z.mem 106 = ↑(q+ys.length*n) ∧ Rows z.mem q ys ∧
    WordsAt z.mem q (CorrInit.moveWords ys) :=
  ⟨r.batch.dense.1, r.batch.dense.2.1, r.batch.dense.2.2,
    CorrInit.moves_iff.mpr r.batch.dense.2.2⟩

theorem installed : ∃ c, Installed p B t c us z.mem := by
  obtain ⟨c, ready⟩ := r.batch.ready.ready
  exact ⟨c, r.entry.raw.space, ready, r.batch.ready.fuel, r.batch.ready.spill⟩

/-- Elapsed times at the real intermediate state, without resetting clocks. -/
theorem cost :
    let d := params p B t us R s.pc
    v.time ≤ s.time + prepTime p m n R.length s.pc ∧
    k ≤ 7 + R.length * (d.callSteps + (16*n+22)) ∧
    z.time ≤ v.time + (7*d.unit + R.length * (d.callTime + (16*n+22)*d.unit)) := by
  refine ⟨?_, r.batch.cost.1, r.batch.cost.2.1⟩
  have time := r.prepSpan.time
  rw [prep_ticks] at time
  exact time

theorem time :
    z.time ≤ s.time + (prepTime p m n R.length s.pc + (params p B t us R s.pc).time) := by
  rw [← Nat.add_assoc]
  exact r.batch.time.trans (Nat.add_le_add_right r.cost.1 _)

end Execution

#print axioms run_pass
#print axioms Execution.law
#print axioms Execution.dense
#print axioms Execution.peak
#print axioms Execution.cost

end CVPRelease.CorrPass
