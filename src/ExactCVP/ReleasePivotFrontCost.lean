import ExactCVP.ReleasePivotFrontPlaced

/-! # Polynomial price at an arbitrary program counter -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

theorem text_size : (lowered text).size = 224 := by decide +kernel

theorem length (pc : ℕ) : (program pc).length = 224 := by
  rw [program,LinftySVP.Algorithm.Structured.fragment_length,text_size]

/-- Covers the last data address and the return PC, independently of
the rest of the host. Only bit lengths of base addresses occur. -/
def addressWidth (F n pc : ℕ) := F.size + 2*n.size + pc.size + 9

def operandWidth (F n w pc : ℕ) := width n w + addressWidth F n pc + 2

def rate (F n w pc : ℕ) :=
  1 + 3*addressWidth F n pc + (operandWidth F n w pc + 1)^2

def fee (F n w pc : ℕ) := rate F n w pc * ticks n w

variable {r : ℕ}

theorem data_bits (F : ℕ) {n : ℕ} (hr : r ≤ n) :
    (stop F r n).size ≤ F.size + 2*n.size + 3 := by
  have dim := Nat.size_le_size hr
  have sq := ScalarBounds.size_mul dim dim
  have full := ScalarBounds.size_mul (le_rfl : n.size ≤ n.size) (le_rfl : n.size ≤ n.size)
  have base := ScalarBounds.size_add (m := F) (n := r) (a := F.size + 2*n.size)
    (by omega) (by omega)
  have ptr := ScalarBounds.size_add base (show (r*r).size ≤ _ from by omega)
  exact ScalarBounds.size_add ptr (by omega)

theorem address_le (F pc : ℕ) {n : ℕ} (hr : r ≤ n) :
    (max (stop F r n) (pc+224)).size ≤ addressWidth F n pc := by
  have mem := data_bits F hr
  have code := ScalarBounds.size_add (m := pc) (n := 224) (a := pc.size+8)
    (by omega) ((by decide : (224 : ℕ).size ≤ 8).trans (by omega))
  unfold addressWidth
  rcases le_total (stop F r n) (pc+224) with le | ge
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left ge]
    omega

theorem operands_le (F w pc : ℕ) {n : ℕ} (hr : r ≤ n) :
    ((window F r n w).env (pc+224)).width ≤ operandWidth F n w pc :=
  Nat.add_le_add_right (Nat.add_le_add_left (address_le F pc hr) (width n w)) 2

theorem rate_le (F w pc : ℕ) {n : ℕ} (hr : r ≤ n) :
    (window F r n w).unit (pc+224) ≤ rate F n w pc :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (address_le F pc hr)) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (operands_le F w pc hr) 1) 2)

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {P : Prog} {s x y u : RamState} {k j : ℕ} {h : Entry F src w i z s.mem}

namespace Placed

variable (run : Placed (s := s) h P x y u k j)
include run

theorem pc : u.pc = s.pc + 224 := by rw [run.whole.placed.pc,text_size]

theorem span : Span (window F (n-i.val) n w) (s.pc+224) P s u (7+(k+j)) :=
  run.whole.placed.span _ (by rw [text_size])

theorem bounds : LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s (7+(k+j))
    (stop F (n-i.val) n) (operandWidth F n w s.pc) :=
  run.span.prefix.mono le_rfl (operands_le F w s.pc (Nat.sub_le ..))

/-- The charge can also be taken at the actual number of instructions. -/
theorem time : u.time ≤ s.time + rate F n w s.pc * (7+(k+j)) :=
  run.span.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (rate_le F w s.pc (Nat.sub_le ..))) _)

theorem time_bound : u.time ≤ s.time + fee F n w s.pc :=
  run.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ run.whole.bound) _)

theorem resume (fuel : ℕ) : ramRun P (7+(k+j)+fuel) s = ramRun P fuel u := by
  rw [LinftySVP.Algorithm.run_add,run.whole.actual,PMF.pure_bind]

theorem during {d : ℕ} {v : RamState} (early : d ≤ 7+(k+j)) (mem : v ∈ (ramRun P d s).support) :
    v.halted = false ∧ SameOutside (writes F (n-i.val) n (Pivot.active z)) s.mem v.mem ∧
    Kept h v.mem ∧ v.time ≤ u.time ∧ v.peak ≤ u.peak := by
  obtain ⟨fr,live⟩ := run.whole.during _ early _ mem
  obtain ⟨a,ha,rest⟩ := LinftySVP.Algorithm.run_support_extend P s v early mem
  rw [run.whole.actual,PMF.mem_support_pure_iff] at ha
  subst a
  exact ⟨live,fr,kept h fr,FasterSVP.RAM.run_mono _ _ _ _ rest⟩

end Placed

#print axioms text_size
#print axioms address_le
#print axioms rate_le
#print axioms Placed.bounds
#print axioms Placed.time_bound
#print axioms Placed.during

end CVPRelease.PivotFront
