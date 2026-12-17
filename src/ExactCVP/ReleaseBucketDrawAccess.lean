import ExactCVP.ReleaseBucketDrawCost
import ExactCVP.ReleaseBucketDrawCoins

/-! # Read footprint, signed rows and dynamic instruction counts -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {P : LinftySVP.Algorithm.Program} {s y : LinftySVP.Algorithm.State} {u n Q b p i : ℕ}

/-- A caller may supply any physical base PC. -/
def program (pc : ℕ) : LinftySVP.Algorithm.Program := image code pc

theorem program_length (pc : ℕ) : (program pc).length = 50 := rfl

/-- Only the four used arguments, the work registers, the descriptor bank
and the compiler's control cell can be sources. -/
def sourceReg (a : ℕ) : Bool :=
  decide ((20 ≤ a ∧ a ≤ 23) ∨ (100 ≤ a ∧ a ≤ 102) ∨ a = 104 ∨
    (200 ≤ a ∧ a ≤ 213) ∨ a = 256)

def noLoad : LinftySVP.Algorithm.Instr → Bool
  | .load .. => false
  | _ => true

theorem source_check (pc : ℕ) (m : LinftySVP.Algorithm.Memory) :
    (program pc).all (fun op => noLoad op && (sources m op).all sourceReg) = true := rfl

theorem actual_sources (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    AtSteps P (ticks u n) s fun m op =>
      (∀ a b, op ≠ .load a b) ∧ (∀ a ∈ sources m op, sourceReg a = true) := by
  intro i hi y hy _ op fetch
  have inside : op ∈ program s.pc := by
    refine Pilot.B.draw_local_fetch placed ?_ hi hy fetch
    intro R atR v hv
    obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
      pos e live atR
    exact (path.call.prefix_safe le_rfl hv).1
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (source_check s.pc y.mem) op inside)
  refine ⟨?_, List.all_eq_true.mp ok.2⟩
  rintro a b rfl
  exact Bool.false_ne_true ok.1

/-- Even the effective store address and price ignore all high words
and the row pointer. In particular the old tape is never consulted. -/
theorem blind (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    AtSteps P (ticks u n) s fun m op => ∀ v : LinftySVP.Algorithm.Memory,
      (∀ a, a ≤ 256 → a ≠ 103 → v a = m a) →
      operands v op = operands m op ∧ memoryAddresses v op = memoryAddresses m op ∧
      writeTarget v op = writeTarget m op ∧
      LinftySVP.Algorithm.instructionCost v op = LinftySVP.Algorithm.instructionCost m op := by
  intro i hi y hy ok op fetch v eq
  apply sources_sound
  intro a ha
  have used := (actual_sources high pos e live placed i hi y hy ok op fetch).2 a ha
  simp only [sourceReg, decide_eq_true_eq] at used
  exact eq a (by omega) (by omega)

/-- Signed input in row-major order, with no bound on coefficient size. -/
def RowsAt (m : LinftySVP.Algorithm.Memory) (b : ℕ) (xs : List (Spec.Coeff n)) : Prop :=
  ∀ i : Fin xs.length, ∀ a : Fin n, m (b+i.val*n+a.val) = xs.get i a

theorem rows_frame {xs : List (Spec.Coeff n)} {m v : LinftySVP.Algorithm.Memory}
    (fr : SameOutside (writes u n p) m v) (hb : 256 < b)
    (sep : apart b (xs.length*n) p (len u n)) (rows : RowsAt m b xs) : RowsAt v b xs := by
  intro i a
  refine (high_frame fr _ (by omega) ?_).trans (rows i a)
  have bound := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at bound
  rw [xp_eq]
  rcases sep with before | after <;> omega

theorem rows_prefix {xs : List (Spec.Coeff n)}
    (high : 257 < p) (pos : 0 < xs.length) (e : Entry s.mem xs.length n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc))
    (hb : 256 < b) (sep : apart b (xs.length*n) p (len xs.length n))
    (rows : RowsAt s.mem b xs) (hi : i ≤ ticks xs.length n)
    (hy : y ∈ (run P i s).support) : RowsAt y.mem b xs :=
  rows_frame ((prefixIn high pos e P s rfl live placed).frame i hi y hy) hb sep rows

/-- The dynamic set of random fetch times for any choice of supported
states. Even choices drawn from different executions give the same set. -/
def coinTimes (u n : ℕ) : Finset ℕ :=
  (Finset.range (len u n)).image fun t => setupTicks u + 6 + 8*t

theorem coinTimes_card (u n : ℕ) : (coinTimes u n).card = len u n := by
  unfold coinTimes
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b eq
  change setupTicks u + 6 + 8*a = setupTicks u + 6 + 8*b at eq
  omega

theorem physical_coins (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc))
    (state : ℕ → LinftySVP.Algorithm.State) (valid : ∀ i < ticks u n, state i ∈ (run P i s).support) :
    {i | i < ticks u n ∧ ∃ a, P[(state i).pc]? = some (.randBit a)} =
      (coinTimes u n : Set ℕ) ∧ (coinTimes u n).card = k u * n + k u := by
  refine ⟨?_, coinTimes_card u n⟩
  ext i
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, coinTimes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hi, a, fetch⟩
    obtain ⟨_, t, ht, eq⟩ :=
      (coin_schedule high pos e live placed i hi _ (valid i hi) a).mp fetch
    exact ⟨t, ht, eq.symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hi : setupTicks u + 6 + 8*t < ticks u n := by rw [ticks, tape_ticks]; omega
    exact ⟨hi, 23, (coin_schedule high pos e live placed _ hi _ (valid _ hi) 23).mpr
      ⟨rfl, t, ht, rfl⟩⟩

#print axioms code
#print axioms program
#print axioms source_check
#print axioms actual_sources
#print axioms blind
#print axioms rows_prefix
#print axioms physical_coins

end CVPRelease.BucketDraw
