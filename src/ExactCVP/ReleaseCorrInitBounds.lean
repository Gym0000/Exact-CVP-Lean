import ExactCVP.ReleaseCorrInitPlaced

/-! # Explicit bit-length fees and the protected cells at every prefix -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

/-- Width in bits of the largest incoming scalar potentially bigger than
the end of the prepended row. Base, length, dimension and product fit below it. -/
def initBits (p : Config) (m pc : ℕ) :=
  max pc.size (max p.moveBase.size (max p.matrixBase.size
    (max p.targetBase.size (max m.size p.cap.size))))

def updateBits (src dst n pc : ℕ) :=
  max pc.size (max src.size (max dst.size n.size))

private theorem size_max (a b : ℕ) : (max a b).size = max a.size b.size := by
  rcases le_total a b with le | le
  · rw [max_eq_right le, max_eq_right (Nat.size_le_size le)]
  · rw [max_eq_left le, max_eq_left (Nat.size_le_size le)]

private theorem size_pc (pc : ℕ) {d : ℕ} (le : d ≤ 63) : (pc+d).size ≤ pc.size+6 := by
  apply Nat.size_le.mpr
  have : pc < 2^pc.size := Nat.size_le.mp le_rfl
  rw [pow_add]
  omega

private theorem size_sum (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2^max a.size b.size := Nat.size_le.mp (le_max_left ..)
  have hb : b < 2^max a.size b.size := Nat.size_le.mp (le_max_right ..)
  rw [pow_succ]
  omega

theorem fee_mono {a b : ℕ} (le : a ≤ b) (w k : ℕ) : fee a w k ≤ fee b w k := by
  apply Nat.mul_le_mul_right
  have := Nat.pow_le_pow_left (show w+a+3 ≤ w+b+3 by omega) 2
  omega

/-- The same pointer allowance pays for either initialization entry. -/
theorem setup_charge (p : Config) (m pc k : ℕ) {text : Text} (short : (lowered text).size ≤ 63) :
    charge (p.window m) text pc k ≤ fee (initBits p m pc + 6) 0 k := by
  unfold charge
  apply fee_mono
  simp only [Config.window, size_max, initBits]
  have := size_pc pc short
  omega

/-- No coefficient, target, matrix, old header or scratch width appears. -/
theorem init_charge (p : Config) (m n pc : ℕ) :
    charge (p.window m) initText pc (initTicks n) ≤
      fee (initBits p m pc + 6) 0 (8*n+94) := by
  rw [(ticks n).1]
  exact setup_charge p m pc _ (by rw [init_size]; decide)

theorem replace_charge (src dst pc : ℕ) (x : Fin n → ℤ) :
    charge (copyWindow src dst x) replaceText pc (replaceTicks n) ≤
      fee (updateBits src dst n pc + 6) (rowWidth x) (8*n+7) := by
  rw [charge, replace_size, (ticks n).2]
  apply fee_mono
  simp only [copyWindow, size_max, updateBits]
  have := size_pc pc (d := 14) (by decide)
  have := size_sum src n
  have := size_sum dst n
  omega

theorem init_time (r : Initialized p B t c us P s z) :
    z.time ≤ s.time + fee (initBits p m s.pc + 6) 0 (8*n+94) :=
  r.time.trans (Nat.add_le_add_left (init_charge ..) _)

theorem replace_time (r : Updated p B t src x us P s z) :
    z.time ≤ s.time +
      fee (updateBits src (p.cp (count us) n) n s.pc + 6) (rowWidth x) (8*n+7) :=
  r.time.trans (Nat.add_le_add_left (replace_charge ..) _)

/-- Register 256 is the compiler's control cell. The full high prefix from
257 to the scores, all scores, the fuel, spill, candidates and point survive. -/
structure Protected (p : Config) (m n N : ℕ) (u v : Memory) : Prop where
  ports : ∀ a, 100 ≤ a → a < 120 → v a = u a
  prior : ∀ a, 257 ≤ a → a < p.base → v a = u a
  scores : ∀ a, p.base ≤ a → a < p.desc N → v a = u a
  reserve : ∀ a, p.desc N + 8 ≤ a → a < p.cp N n+n → v a = u a
  matrix : ∀ (i : Fin m) (j : Fin n),
    v (p.matrixBase+i.val*n+j.val) = u (p.matrixBase+i.val*n+j.val)
  target : ∀ i : Fin m, v (p.targetBase+i.val) = u (p.targetBase+i.val)
  movesAndTail : ∀ a, p.moveBase ≤ a → v a = u a

theorem Space.protected (h : Space p m n N) {a b : Memory}
    (fr : SameOutside (initWrites p N n) a b) : Protected p m n N a b := by
  have bounds := h.bounds
  have := h.high
  have low : p.base ≤ p.desc N := Nat.le_add_right ..
  refine ⟨fun i lo hi => fr _ (h.prior (by omega) (by omega) (by omega)),
    fun i lo hi => fr _ (h.prior (by omega) (by omega) (by omega)),
    fun i lo hi => fr _ (h.prior (by omega) (by omega) hi),
    fun i lo hi => fr _ (h.reserve lo (by omega)), ?_, ?_, ?_⟩
  · exact fun i j => fr _ (h.keep (by have := h.matrix; omega) (h.matrixFree i j))
  · exact fun i => fr _ (h.keep (by have := h.target; omega) (h.targetFree i))
  · exact fun i hi => fr _ (h.keep (by omega) (by rw [mem_rg]; omega))

theorem init_protected (r : Initialized p B t c us P s z)
    (le : k ≤ initTicks n) (hv : v ∈ (run P k s).support) :
    Protected p m n (count us) s.mem v.mem :=
  r.output.space.protected (r.writes.frame _ le v hv)

theorem replace_protected (r : Updated p B t src x us P s z)
    (le : k ≤ replaceTicks n) (hv : v ∈ (run P k s).support) :
    (∀ a, 18 ≤ a → a < 256 → v.mem a = s.mem a) ∧
    (∀ a, 257 ≤ a → (a < p.cp (count us) n ∨ p.cp (count us) n+n ≤ a) →
      v.mem a = s.mem a) := by
  have bounds := r.output.space.bounds
  have fr := r.writes.frame _ le v hv
  constructor <;> intro a lo hi <;> apply fr <;> rw [mem_rowWrites] <;> omega

#print axioms init_time
#print axioms replace_time
#print axioms init_protected
#print axioms replace_protected

end CVPRelease.CorrInit
