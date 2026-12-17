import ExactCVP.ReleaseCleanSetupCost

/-! # One returning execution at arbitrary placement -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem Output.restore (scale : Scaled A t D.e X V)
    (out : Output (limited D xs.length) xs.length (answer (limited D xs.length) A t xs) v) :
    Output D xs.length (answer D A t xs) v := by
  rw [limited_answer scale] at out
  exact ⟨out.count, out.address, out.rows, out.dense, out.next⟩

noncomputable def arena (D : Descriptor) (u m n : ℕ) (v : Mem) :=
  window D u m n (dataWidth D u m n v)

theorem run (h : High D xs.length m n) (input : Input D X V xs v)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q) :
    Runs (arena D xs.length m n v) text v (ticks D xs.length m n) (writes D A t X V xs)
      (Output D xs.length (answer D A t xs)) := by
  apply (limit_run (W := arena D xs.length m n v) h le_rfl width_gate input).seq
  intro b _ limitedInput
  apply (exact_run h.limitedHigh le_rfl limitedInput input.fits width_joint scale qpos).result
  exact fun _ _ out => Output.restore scale out

/-- The witnesses retain the initial guard, all pointer computations and
the downstream placed execution, with a common program and code limit. -/
structure Placed (L : ℕ) (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ)
    (X : IntTable m n) (V : Fin m → ℤ) (xs : List (Coeff n)) (P : Prog) (s z : CPU) (k : ℕ) :
    Prop where
  high : High D xs.length m n
  input : Input D X V xs s.mem
  scale : Scaled A t D.e X V
  qpos : 0 < D.q
  phase : Phase (arena D xs.length m n s.mem) L text P s z k (ticks D xs.length m n)
    (writes D A t X V xs)
  parts : ∃ y i j, k = i+j ∧
    Phase (arena D xs.length m n s.mem) L limitText P s y i (limitTicks xs.length) limitRegs ∧
    Input (limited D xs.length) X V xs y.mem ∧
    ExactPlaced (arena D xs.length m n s.mem) L (limited D xs.length) A t X V xs P y z j
  out : Output D xs.length (answer D A t xs) z.mem

theorem limit_placed (h : High D xs.length m n) (input : Input D X V xs s.mem)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (lim : s.pc+381 ≤ L) :
    ∃ y i, Phase (arena D xs.length m n s.mem) L limitText P s y i (limitTicks xs.length)
        limitRegs ∧ Input (limited D xs.length) X V xs y.mem ∧
      AtPC P y.pc (exactProgram y.pc) ∧ y.pc+356 ≤ L := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq limitText exactText)) s.pc) at code
  have f := limit_run (W := arena D xs.length m n s.mem) h le_rfl width_gate input
  obtain ⟨y, i, step, result⟩ := phase_run f live code.first (L := L) (by rw [limit_size]; omega)
  have pc : y.pc = s.pc+25 := step.path.pc
  exact ⟨y, i, step, result, step.next code, by omega⟩

theorem join {mid : CPU} {i j : ℕ} (h : High D xs.length m n) (input : Input D X V xs s.mem)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc))
    (first : Phase (arena D xs.length m n s.mem) L limitText P s mid i (limitTicks xs.length)
      limitRegs) (args : Input (limited D xs.length) X V xs mid.mem)
    (last : ExactPlaced (arena D xs.length m n s.mem) L (limited D xs.length) A t X V xs P mid z j) :
    Placed L D A t X V xs P s z (i+j) :=
  ⟨h, input, scale, qpos, first.join last.phase live code, ⟨mid, i, j, rfl, first, args, last⟩,
    Output.restore scale last.out⟩

theorem placed (h : High D xs.length m n) (input : Input D X V xs s.mem)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (lim : s.pc+381 ≤ L) :
    ∃ z k, Placed L D A t X V xs P s z k := by
  obtain ⟨mid, i, first, args, linked, room⟩ := limit_placed h input live code lim
  obtain ⟨z, j, last⟩ := exact_placed (W := arena D xs.length m n s.mem) h.limitedHigh le_rfl
    args input.fits width_joint scale qpos first.path.live linked room
  exact ⟨z, i+j, join h input scale qpos live code first args last⟩

theorem Placed.runs (p : Placed L D A t X V xs P s z k) :
    Runs (arena D xs.length m n s.mem) text s.mem (ticks D xs.length m n) (writes D A t X V xs)
      (fun v => v = z.mem ∧ Output D xs.length (answer D A t xs) v) :=
  ⟨z.mem, k, p.phase.trace.steps, p.phase.path.bound, ⟨rfl, p.out⟩,
    p.phase.trace.frame, p.phase.trace.writes⟩

theorem Placed.charge (p : Placed L D A t X V xs P s z k) :
    z.time ≤ s.time + timeBound D xs.length m n (dataWidth D xs.length m n s.mem) L :=
  p.phase.path.charge.trans (Nat.add_le_add_left price_le _)

theorem Placed.words (p : Placed L D A t X V xs P s z k) :
    LinkedBounds.PrefixBounds P s k (nextFree D xs.length n)
      (wordBound D xs.length m n (dataWidth D xs.length m n s.mem) L) :=
  p.phase.path.span.prefix.mono le_rfl word_bits

#print axioms run
#print axioms placed
#print axioms Placed.runs
#print axioms Placed.charge
#print axioms Placed.words

end CVPRelease.CleanSetup
