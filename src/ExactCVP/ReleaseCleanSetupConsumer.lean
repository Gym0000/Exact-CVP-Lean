import ExactCVP.ReleaseCleanSetupFrame

/-! # Consuming the ordered survivors of correction -/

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

variable {us raw : List (Coeff n)} {r : ℚ}

def survivors (D : Descriptor) (A : Basis m n) (t : Fin m → ℚ) (r : ℚ)
    (us raw : List (Coeff n)) :=
  CleanList.survivors A t us raw (CleanList.cap A D.d r)

/-- The exact entry literally instantiates the downstream consumer at the
given correction parameter, in the CPU state returned by setup. -/
theorem exact_consumer (hx : xs = survivors D A t r us raw)
    (h : High D xs.length m n) (bound : nextFree D xs.length n ≤ W.hi)
    (input : Input D X V xs s.mem) (fit : Represent.Fits w X V xs)
    (wide : CleanJoint.width (params D xs.length n) w m n ≤ W.width)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (exactProgram s.pc)) (lim : s.pc+356 ≤ L) :
    ∃ z k, ExactPlaced W L D A t X V xs P s z k ∧
      TrimRAM.readRows n z.mem = CleanList.program A t r (margin D) D.d D.a us raw ∧
      TrimRAM.readRows n z.mem = Lists.finish A t r (margin D) D.d D.a us raw := by
  subst xs
  obtain ⟨mid, i, first, ready, next, linked, room⟩ := setup_placed h bound input wide live code lim
  obtain ⟨z, j, last, rows, _, _, finish, _⟩ := CleanJoint.consumer (r := r) (us := us)
    (raw := raw) (h.layout bound) ready fit wide scale qpos first.path.live linked room
  exact ⟨z, i+j, join_exact live code first ready next last, rows, finish⟩

private theorem numerator_size (k : ℕ) : ∃ x : ℚ, x.num.natAbs.size = k := by
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    refine ⟨((2^k : ℕ) : ℚ), ?_⟩
    rw [Rat.num_natCast, Int.natAbs_natCast, Nat.size_pow]

/-- Only the fuel matters for identifying the *already resident* stream.
If the internal cutoff descriptor sets d to zero, move its bit count into
the auxiliary numerator's bit count. This witness is used solely in the
proof of the consumer precondition. No RAM word or correction is changed. -/
theorem same_fuel (D : Descriptor) (A : Basis m n) (u : ℕ) (r : ℚ) :
    ∃ r' : ℚ, CleanList.cap A (limited D u).d r' = CleanList.cap A D.d r := by
  by_cases big : u.size < exponent D
  · obtain ⟨r', eq⟩ := numerator_size (D.d.size + r.num.natAbs.size)
    refine ⟨r', ?_⟩
    simp only [limited, ite_eq_left big, CleanList.cap, ScalarBounds.bits_eq_size, eq]
    have zero : Nat.size 0 = 0 := rfl
    omega
  · exact ⟨r, by simp [limited, big]⟩

/-- The correction inputs, signed margin and public cutoff in both
identities are the original ones, including when the gate fires. -/
theorem consumer (hx : xs = survivors D A t r us raw) (h : High D xs.length m n)
    (input : Input D X V xs s.mem) (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let ys := CleanList.program A t r (margin D) D.d D.a us raw
    ∃ z k, Placed (s.pc+381) D A t X V xs P s z k ∧
      Output D xs.length ys z.mem ∧
      TrimRAM.readRows n z.mem = Lists.finish A t r (margin D) D.d D.a us raw ∧
      z.time ≤ s.time + timeBound D xs.length m n (dataWidth D xs.length m n s.mem) (s.pc+381) := by
  obtain ⟨mid, i, first, args, linked, room⟩ := limit_placed h input live code le_rfl
  obtain ⟨r', eq⟩ := same_fuel D A xs.length r
  have same : xs = survivors (limited D xs.length) A t r' us raw := by
    rw [survivors, eq]; exact hx
  obtain ⟨z, j, last, read, _⟩ := exact_consumer (W := arena D xs.length m n s.mem)
    same h.limitedHigh le_rfl args input.fits width_joint scale qpos first.path.live linked room
  have p := join h input scale qpos live code first args last
  have correct : answer D A t xs = CleanList.program A t r (margin D) D.d D.a us raw := by
    rw [hx]; rfl
  have out := p.out
  rw [correct] at out
  have aux : TrimRAM.readRows n z.mem = answer (limited D xs.length) A t xs := by
    conv => rhs; arg 4; rw [same]
    exact read
  rw [limited_answer scale, correct] at aux
  exact ⟨z, i+j, p, out, aux.trans (CleanList.program_eq ..), p.charge⟩

#print axioms exact_consumer
#print axioms same_fuel
#print axioms consumer

end CVPRelease.CleanSetup
