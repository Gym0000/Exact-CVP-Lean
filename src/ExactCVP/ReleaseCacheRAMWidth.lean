import ExactCVP.ReleaseCacheRAMPlaced

/-! # A concrete polynomial envelope from the three pointer lengths and input width -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

open ScalarBounds (size_add size_mul)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

def limit (p q a m n : ℕ) :=
  max (max (p+(n+1)*m) (q+(n+1)*m)) (a+cells n)

def window (p q a m n w : ℕ) : Window :=
  ⟨258,limit p q a m n,3*GramActual.field m n w,by decide⟩

/-- For cache construction, the two read-only sources may overlap. -/
structure Buffers (p q a m n : ℕ) : Prop where
  pLow : 257 < p
  qLow : 257 < q
  low : 257 < a
  pivots : Disjoint (rg p ((n+1)*m)) (rg a (cells n))
  originals : Disjoint (rg q ((n+1)*m)) (rg a (cells n))

theorem Buffers.layout (h : Buffers p q a m n) (w : ℕ) :
    Layout (window p q a m n w) p q a m n :=
  ⟨h.pLow,h.qLow,h.low,(le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..),le_max_right ..,h.pivots,h.originals⟩

theorem denominator_fits (p q a m n : ℕ) (hd : bits D ≤ w) :
    bits D ≤ ((window p q a m n w).env 0).width := by
  simp only [Window.env,window,GramActual.field_eq]
  omega

def addressBudget (p q a m n pc : ℕ) :=
  p.size + q.size + a.size + m + 2*n + pc.size + 12

theorem limit_size (p q a m n pc : ℕ) {l : ℕ} (hl : l ≤ 302) :
    addressBits (max (limit p q a m n) (pc+l)) ≤ addressBudget p q a m n pc := by
  have maxSize {u v b : ℕ} (hu : u.size ≤ b) (hv : v.size ≤ b) :
      (max u v).size ≤ b := by
    rcases le_total u v with le|le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs : (n+1).size ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have rect := size_mul hs hm
  have square := size_mul hn hn
  have three := size_mul (by decide : Nat.size 3 ≤ 2) hn
  have aux : (n*n+3*n).size ≤ 2*n+2+1 :=
    size_add (square.trans (by omega)) (three.trans (by omega))
  have len : (cells n).size ≤ 2*n+2+1+1 :=
    size_add aux ((by decide : Nat.size 1 ≤ 1).trans (by omega))
  have lit : l.size ≤ 9 := (Nat.size_le_size hl).trans (by decide)
  let B := p.size + q.size + a.size + m + 2*n + pc.size + 11
  have plus {x y : ℕ} (hx : x.size ≤ B) (hy : y.size ≤ B) :
      (x+y).size ≤ addressBudget p q a m n pc := size_add hx hy
  apply maxSize
  · apply maxSize
    · apply maxSize
      · apply plus <;> unfold B <;> omega
      · apply plus <;> unfold B <;> omega
    · apply plus <;> unfold B <;> omega
  · apply plus <;> unfold B <;> omega

def operandBudget (m n w A : ℕ) := 3*(w+(m+n+w+2)^2) + A + 2
def priceBudget (m n w A : ℕ) := 1 + 3*A + (operandBudget m n w A + 1)^2

theorem field_bound (m n w : ℕ) :
    GramActual.field m n w ≤ w + (m+n+w+2)^2 := by
  have h := GramInteger.workBits_le m n w
  unfold GramInteger.workBits at h
  rw [GramActual.field_eq]
  omega

theorem window_bounds (p q a m n w pc : ℕ) {l : ℕ} (hl : l ≤ 302) :
    let A := addressBudget p q a m n pc
    let W := window p q a m n w
    (W.env (pc+l)).width ≤ operandBudget m n w A ∧ W.unit (pc+l) ≤ priceBudget m n w A := by
  intro A W
  have addr : addressBits (max W.hi (pc+l)) ≤ A := limit_size p q a m n pc hl
  have width : W.width ≤ 3*(w+(m+n+w+2)^2) := Nat.mul_le_mul_left _ (field_bound ..)
  have env : (W.env (pc+l)).width ≤ operandBudget m n w A := by
    simp only [Window.env,operandBudget]
    omega
  refine ⟨env,?_⟩
  change 1 + 3*addressBits (max W.hi (pc+l)) + ((W.env (pc+l)).width + 1)^2 ≤ _
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (Nat.add_le_add_right env _) _)

variable {z v : State} {P : Program} {t : Text} {l steps : ℕ} {E : Finset ℕ}
  {post : Memory → Prop}

theorem Charged.polynomial (h : Charged (window p q a m n w) P z v t l steps E post)
    (len : l ≤ 302) :
    let A := addressBudget p q a m n z.pc
    PrefixBounds P z steps (limit p q a m n) (operandBudget m n w A) ∧
      v.time ≤ z.time + priceBudget m n w A * steps := by
  have bound := window_bounds p q a m n w z.pc len
  exact ⟨h.bounds.mono le_rfl bound.1,
    h.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound.2) _)⟩

/-- Full execution with no window or intermediate size assumptions. The same input
width pays for the original integer columns, target and D. -/
theorem release (lay : Buffers p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y z.mem) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ w)
    (live : z.halted = false) (here : At P z.pc (fullProgram z.pc)) :
    let A := addressBudget p q a m n z.pc
    ∃ v, Charged (window p q a m n w) P z v fullText 163 (fullTicks m n)
        (fullWrites p a m n) (Complete p q a D X y) ∧
      PrefixBounds P z (fullTicks m n) (limit p q a m n) (operandBudget m n w A) ∧
      v.time ≤ z.time + priceBudget m n w A * fullTicks m n ∧
      WordsAt v.mem a (words (LevelReuse.extract D X y (GramCore.run X y n))) := by
  obtain ⟨v,done,_⟩ := full_placed (lay.layout w) sep h ind small pos
    (denominator_fits _ _ _ _ _ den) le_rfl live here
  have cost := done.polynomial (by decide)
  exact ⟨v,done,cost.1,cost.2,done.result.cache.flat⟩

#print axioms window
#print axioms addressBudget
#print axioms operandBudget
#print axioms priceBudget
#print axioms window_bounds
#print axioms release
end CVPRelease.CacheRAM
