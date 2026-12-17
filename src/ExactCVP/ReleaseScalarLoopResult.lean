import ExactCVP.ReleaseScalarLoopIteration

/-! # Stable return interface for a caller of the scalar sampler -/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)

variable {m : Memory} {q c : ℚ} {p src d : ℕ} {hq : 0 < q}
  {x : Scalar.Tape (tapeSize q c p)} {a : Option ℤ}

/-- Number of consumed slots. The total reservation is independent of this number. -/
def used (m : ℕ → ℤ) := (m 246).toNat

/-- Public postcondition. `stopping` supplies the exact first-hit or
exhaustion witness and the final pair. `plan` includes the attempt count. -/
structure Result (hq : 0 < q) (src : ℕ) (x : Scalar.Tape (tapeSize q c p))
    (m : Memory) : Prop where
  scalar : m 244 = IntegerSampler.program q c (1 / 2 ^ p) (Scalar.reindex (tape_eq hq c p) x)
  plan : (IntegerSampler.plan q c (1 / 2 ^ p)).run (Scalar.reindex (tape_eq hq c p) x) =
    (used m, m 244)
  counter : m 246 = (used m : ℤ)
  guard : m 245 = 0
  control : m 256 = 1
  header : Header m q c p
  cursor : m 225 = ((src + used m * blockSize q c p : ℕ) : ℤ)
  tags : Pilot.B.Tagged m src (List.ofFn x)
  stopping : ∃ a, Stop x (used m) a ∧ Registers c (used m) 0 a m ∧ Last x (used m) a m

theorem Final.result (f : Final src x d a m) (s : Stop x d a)
    (plan : (IntegerSampler.plan q c (1 / 2 ^ p)).run (Scalar.reindex (tape_eq hq c p) x) =
      (d, a.getD (ScalarBounds.nearest c))) : Result hq src x m := by
  have e : used m = d := by rw [used, f.position.regs.counter, Int.toNat_natCast]
  subst d
  have res := f.position.regs
  have r := f.position.resident
  exact ⟨res.scalar.trans (congrArg Prod.snd plan).symm,
    plan.trans (congrArg (Prod.mk _) res.scalar.symm), res.counter,
    by simp [res.guard], f.control, r.header, r.cursor, r.data, ⟨a, s, res, f.last⟩⟩

theorem Result.used_eq (r : Result hq src x m) :
    used m = ((IntegerSampler.plan q c (1 / 2 ^ p)).run
      (Scalar.reindex (tape_eq hq c p) x)).1 :=
  (congrArg Prod.fst r.plan).symm

theorem Result.bounds (r : Result hq src x m) : 0 < used m ∧ used m ≤ attempts p := by
  obtain ⟨_, s, _⟩ := r.stopping
  exact s.bounds

theorem Result.suffix (r : Result hq src x m) :
    Pilot.B.Tagged m (m 225).toNat ((List.ofFn x).drop (used m * blockSize q c p)) := by
  rw [r.cursor, Int.toNat_natCast]
  exact Roll.tagged_drop r.tags _

theorem Result.at_stop (r : Result hq src x m) (s : Stop x d a) :
    used m = d ∧ Registers c d 0 a m ∧ Last x d a m := by
  obtain ⟨b, stop, reg, last⟩ := r.stopping
  obtain ⟨same, eq⟩ := stop.unique s
  subst d a
  exact ⟨rfl, reg, last⟩

/-- An earlier pass at the mode still has status one. No condition is
imposed on any later pair. -/
theorem Result.success (r : Result hq src x m) {i : Fin (attempts p)} {k : ℤ}
    (earlier : Rejected x i.val) (win : slot x i = some k) :
    m 242 = 1 ∧ m 243 = k ∧ m 244 = k ∧ m 246 = ((i.val+1 : ℕ) : ℤ) ∧
    m 225 = ((src + (i.val+1) * blockSize q c p : ℕ) : ℤ) ∧
    Words m (pair x i).1.val (pair x i).2.val := by
  obtain ⟨eq, reg, j, count, _, args, ans⟩ := r.at_stop (.hit i k earlier win)
  have same : i = j := Fin.ext (Nat.succ.inj count)
  subst j
  change m 242 = 1 ∧ m 243 = k at ans
  exact ⟨ans.1, ans.2, reg.scalar, reg.counter, by rw [r.cursor, eq], args⟩

theorem Result.exhausted (r : Result hq src x m) (all : ∀ i, slot x i = none) :
    m 242 = 0 ∧ m 244 = ScalarBounds.nearest c ∧ m 246 = (attempts p : ℤ) ∧
      m 225 = ((src + tapeSize q c p : ℕ) : ℤ) := by
  obtain ⟨eq, reg, _⟩ := r.at_stop (.exhausted all)
  exact ⟨reg.status, reg.scalar, reg.counter, by rw [r.cursor, eq]; rfl⟩

theorem Result.status_zero_iff (r : Result hq src x m) :
    m 242 = 0 ↔ ∀ i, slot x i = none := by
  refine ⟨fun zero => ?_, fun all => (r.exhausted all).1⟩
  obtain ⟨a, stop, reg, _⟩ := r.stopping
  cases a with
  | none =>
    have all {n : ℕ} (s : Stop x n none) : ∀ i, slot x i = none := by
      cases s with
      | exhausted h => exact h
    exact all stop
  | some k =>
    have one : m 242 = 1 := reg.status
    omega

theorem Result.scalar_bits {w : ℕ} (r : Result hq src x m) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) : bits (m 244) ≤ w+p+5 := by
  have mem := (IntegerSampler.release hq (ScalarBounds.dyadic_pos p) c).2.1
    (Scalar.reindex (tape_eq hq c p) x)
  rw [← r.scalar] at mem
  have sz := ((ScalarBounds.shifted_bounds hq hw hc hp).candidate _ mem).signed
  rw [ScalarBounds.signedBits_eq] at sz
  exact (Nat.le_succ _).trans sz

end CVPRelease.ScalarLoop
