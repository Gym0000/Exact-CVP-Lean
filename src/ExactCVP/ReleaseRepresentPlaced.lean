import ExactCVP.ReleaseRepresentRun

/-! # Charged execution at an arbitrary location in a caller -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC
open Split (IntTable)

variable {m n w u d L k : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s z : CPU} {P : Prog}
  {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

def rate (m n : ℕ) := m*(10*n+17)+18*n+111

theorem ticksFor_eq (u m n k : ℕ) :
    ticksFor u m n k = u*(m*(10*n+17)+10*n+96) + k*(8*n+15) + 52 := by
  rw [ticksFor, selectTicks, copyTicks, (ScoreRAM.table_rate ..).1, ParityKeys.rate,
    DistinctRows.gather_rate]
  ring

theorem ticks_eq (u m n : ℕ) : ticks u m n = u*rate m n + 52 := by
  rw [ticks, ticksFor_eq, rate]
  ring

theorem ticks_le (u m n : ℕ) : ticks u m n ≤ (u+1)*rate m n := by
  rw [ticks_eq, Nat.succ_mul, rate]
  omega

/-- A log-cost time bound, with payload width w and address width d.
The price includes the caller's code location and the arithmetic operands. -/
def timeBound (u m n w d : ℕ) := (u+1)*(rate m n * ParityKeys.priceFor w d)

theorem time_le (width : (max W.hi L).size ≤ d) :
    W.unit L * ticks u m n ≤ timeBound u m n W.width d := by
  rw [ParityKeys.price_eq, Nat.mul_comm, timeBound, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (ticks_le ..) (ParityKeys.price_mono width)

/-- One actual execution supplies the prefix write certificate, charged
span, return state and saved input data at every reachable tick. -/
structure Placed (W : Window) (B : Bases) (A : Spec.Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Spec.Coeff n))
    (L : ℕ) (P : Prog) (s z : CPU) (k : ℕ) : Prop where
  path : DistinctRows.Placed W L text P s z k
    (ticksFor xs.length m n (ids X V xs).length) (writes B X V xs)
  result : Result s.mem B A t X V xs z.mem
  every : ∀ j ≤ k, ∀ y ∈ (execute P j s).support, Preserved B X V xs s.mem y.mem

theorem Placed.tick_bound (h : Placed W B A t X V xs L P s z k) :
    k ≤ ticks xs.length m n :=
  h.path.bound.trans (ticksFor_le (ids_le xs))

theorem Placed.charge (h : Placed W B A t X V xs L P s z k) (width : (max W.hi L).size ≤ d) :
    z.time ≤ s.time + timeBound xs.length m n W.width d :=
  h.path.time.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_left _ h.tick_bound).trans (time_le width)) _)

theorem placed (lay : Layout W B xs.length m n) (input : Input B X V xs s.mem)
    (fit : Fits w X V xs) (wide : ScoreRAM.scoreWidth w m n ≤ W.width)
    (scale : Scaled A t e X V) (live : s.halted = false) (code : AtPC P s.pc (program s.pc))
    (limit : s.pc+195 ≤ L) :
    ∃ z k, Placed W B A t X V xs L P s z k := by
  obtain ⟨z, k, path, result⟩ :=
    DistinctRows.place_run (run_precise lay input fit wide scale) live code limit
  exact ⟨z, k, path, result, fun j hj v hv =>
    preserved lay input (fit.scores wide) (path.prefixFrame j hj v hv)⟩

/-- Charge the standard product-denominator representation in terms of
the original rational input length and the signed coefficient allowance. -/
theorem wire_fits (A : Spec.Basis m n) (t : Fin m → ℚ) (hz : ∀ x ∈ xs, Edge.Fits w x) :
    Fits (ScoreRAM.wireWidth A t w) (ScoreRAM.clearedX A t) (ScoreRAM.clearedV A t) xs :=
  ⟨(ScoreRAM.cleared_bits A t w).1, (ScoreRAM.cleared_bits A t w).2, ScoreRAM.list_fit A t hz⟩

theorem canonical_run {v : Mem} (lay : Layout W B xs.length m n)
    (input : Input B (ScoreRAM.clearedX A t) (ScoreRAM.clearedV A t) xs v)
    (hz : ∀ x ∈ xs, Edge.Fits w x)
    (wide : ScoreRAM.scoreWidth (ScoreRAM.wireWidth A t w) m n ≤ W.width) :
    let X := ScoreRAM.clearedX A t
    let V := ScoreRAM.clearedV A t
    Runs W text v (ticks xs.length m n) (writes B X V xs)
      (fun y => Result v B A t X V xs y ∧
        WordsAt y B.work.scores (xs.map (CVPBase.Distance.key A t))) :=
  (run lay input (wire_fits A t hz) wide (canonical A t)).result
    fun _ _ h => ⟨h, ScoreRAM.list_words h.output.values⟩

#print axioms rate
#print axioms timeBound
#print axioms ticksFor_eq
#print axioms ticks_eq
#print axioms ticks_le
#print axioms time_le
#print axioms placed
#print axioms Placed.charge
#print axioms canonical_run

end CVPRelease.Represent
