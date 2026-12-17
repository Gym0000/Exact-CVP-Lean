import ExactCVP.ReleaseCleanSetupReuse

/-! # Direct entry when the full power is itself a requested output -/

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

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

def exactWidth (D : Descriptor) (u m n w : ℕ) :=
  CleanJoint.width (params D u n) w m n

def exactWindow (D : Descriptor) (u m n w : ℕ) :=
  WinnerRAM.window (nextFree D u n) (exactWidth D u m n w)

def exactRate (D : Descriptor) (m n : ℕ) :=
  setupTicks n + (Represent.rate m n + 34 + (16*n + 5*exponent D + 32))

def exactTime (D : Descriptor) (u m n w L : ℕ) :=
  (u+1)*(exactRate D m n * ParityKeys.priceFor (exactWidth D u m n w) (addressBudget D u m n L))

theorem direct_ticks (D : Descriptor) (u m n : ℕ) :
    exactTicks D u m n ≤ (u+1)*exactRate D m n := by
  rw [exactTicks, CleanJoint.ticks, exactRate, Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos u)) le_rfl

theorem direct_price :
    (exactWindow D u m n w).unit L * exactTicks D u m n ≤ exactTime D u m n w L := by
  rw [ParityKeys.price_eq, Nat.mul_comm, exactTime, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (direct_ticks ..) (ParityKeys.price_mono (address_bits (w := w)))

/-- The caller incurs a cost polynomial in the width of the **full**
power of two. Both a and d reach CleanJoint unchanged, and the complete
power, even for an empty stream, is available in register 22. -/
theorem exact_release (h : High D xs.length m n) (input : Input D X V xs s.mem)
    (scale : Scaled A t D.e X V) (qpos : 0 < D.q)
    (live : s.halted = false) (code : AtPC P s.pc (exactProgram s.pc)) :
    let u := xs.length
    let w := dataWidth D u m n s.mem
    let W := exactWindow D u m n w
    let E := exactWrites D A t X V xs
    let L := s.pc+356
    ∃ z k, ExactPlaced W L D A t X V xs P s z k ∧
      Runs W exactText s.mem (exactTicks D u m n) E
        (fun v => v = z.mem ∧ Output D u (answer D A t xs) v) ∧
      execute P k s = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      z.mem 22 = ((2^(D.a+18*D.d) : ℕ) : ℤ) ∧ z.mem 240 = (D.a : ℤ) ∧ z.mem 241 = (D.d : ℤ) ∧
      Output D u (answer D A t xs) z.mem ∧
      k ≤ (u+1)*exactRate D m n ∧ z.time ≤ s.time + exactTime D u m n w L ∧
      LinkedBounds.PrefixBounds P s k (nextFree D u n)
        (exactWidth D u m n w + addressBudget D u m n L + 2) ∧
      PrefixIn exactText s.mem k E ∧ WritePrefix P s k E ∧ SameOutside E s.mem z.mem ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ i, 256 < i →
        (i < D.free ∨ nextFree D u n ≤ i) → b.mem i = s.mem i := by
  intro u w W E L
  obtain ⟨z, k, p⟩ := exact_placed (W := W) h le_rfl input input.fits le_rfl scale qpos
    live code le_rfl
  obtain ⟨_, _, _, _, _, _, _, call⟩ := p.parts
  have path := p.phase.path
  have tr := p.phase.trace
  have words : (W.env L).width ≤ exactWidth D u m n w + addressBudget D u m n L + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left (address_bits (w := w)) _) _
  refine ⟨z, k, p, ⟨z.mem, k, tr.steps, path.bound, ⟨rfl, p.out⟩, tr.frame, tr.writes⟩,
    path.path, path.pc, path.live, call.result.measured.2.1, call.result.kept.saved.a,
    call.result.kept.saved.d, p.out, path.bound.trans (direct_ticks ..),
    path.charge.trans (Nat.add_le_add_left direct_price _), path.span.prefix.mono le_rfl words,
    path.prefixIn, path.writes, path.frame, ?_⟩
  intro j hj b hb i hi away
  apply path.prefixFrame j hj b hb
  intro used
  have := exact_zone (D := D) hi input.fits scale used
  unfold u at away
  omega

#print axioms direct_price
#print axioms exact_release

end CVPRelease.CleanSetup
