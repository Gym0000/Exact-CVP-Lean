import ExactCVP.ReleaseSparsePairsCost

/-! # Writable space and a contiguous placement with explicit address-bit cost -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {m n u v : ℕ} {D : Bases}

variable {W : Window} {p : ℕ}

/-- All possible low writes, including the shared compiler control cell. -/
def low : Finset ℕ := rg 20 18 ∪ rg 40 11 ∪ {52,53,202,215,220,256}

theorem mem_low {j : ℕ} : j ∈ low ↔
    (20 ≤ j ∧ j < 38) ∨ (40 ≤ j ∧ j < 51) ∨ j = 52 ∨ j = 53 ∨
      j = 202 ∨ j = 215 ∨ j = 220 ∨ j = 256 := by
  simp only [low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton, or_assoc]

theorem low_space : low.card = 35 := by decide

theorem search_space (lay : Layout W D m n u v) :
    (searchWrites D (u*v) n).card = 35 + (u*v*n + u*v + n) := by
  have eq : searchWrites D (u*v) n = low ∪ outputs D (u*v) n := by
    ext j
    rw [mem_searchWrites, Finset.mem_union, mem_low]
  have dis : Disjoint low (outputs D (u*v) n) := by
    apply Finset.disjoint_left.mpr
    intro j hj ha
    have := (lay.high ha).1
    rw [mem_low] at hj
    omega
  have apart : Disjoint (rg D.sums (u*v*n) ∪ rg D.scores (u*v)) (rg D.answer n) :=
    Finset.disjoint_union_left.mpr ⟨lay.sumsAnswer, lay.scoresAnswer⟩
  rw [eq, Finset.card_union_of_disjoint dis, low_space, outputs, Finset.card_union_of_disjoint apart,
    Finset.card_union_of_disjoint lay.sumsScores]
  simp [rg]

/-- One possible ABI allocation. It leaves no sentinel or guard word between
arrays, including at empty intervals. The general contracts allow other layouts. -/
def packed (p m n u v : ℕ) : Bases :=
  let y := p + u*n
  let shift := y + v*n
  let matrix := shift + n
  let target := matrix + m*n
  let sums := target + m
  let scores := sums + u*v*n
  ⟨p, y, shift, matrix, target, sums, scores, scores+u*v⟩

def finish (p m n u v : ℕ) := p + u*n + v*n + n + m*n + m + u*v*n + u*v + n

theorem packed_layout (hi : 258 ≤ p) (room : finish p m n u v ≤ W.hi) :
    Layout W (packed p m n u v) m n u v := by
  unfold finish at room
  have read (b d : ℕ) (start : 258 ≤ b) (last : b+d ≤ p+u*n+v*n+n+m*n+m) :
      Readable W (packed p m n u v) (u*v) n b d := by
    refine ⟨⟨start, by omega⟩, Finset.disjoint_left.mpr ?_⟩
    intro j hj inOut
    simp only [packed, outputs, Finset.mem_union, mem_rg] at hj inOut
    omega
  refine ⟨read _ _ hi ?_, read _ _ ?_ ?_, read _ _ ?_ ?_, read _ _ ?_ ?_, read _ _ ?_ ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, apart_disjoint (.inl ?_), apart_disjoint (.inl ?_),
    apart_disjoint (.inl ?_)⟩ <;> dsimp only [packed] <;> omega

private theorem prod_bits (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self y)

private theorem add_bits (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.size_le.mp (le_max_left x.size y.size)
  have := Nat.size_le.mp (le_max_right x.size y.size)
  omega

/-- Even with zero stride, the packed window pays only logarithmically
for the two list lengths. No uncharged, arbitrarily large address is needed. -/
theorem packed_bits (p m n u v : ℕ) :
    (finish p m n u v).size ≤ p.size + m.size + n.size + u.size + v.size + 8 := by
  have h1 := add_bits p (u*n)
  have h2 := add_bits (p+u*n) (v*n)
  have h3 := add_bits (p+u*n+v*n) n
  have h4 := add_bits (p+u*n+v*n+n) (m*n)
  have h5 := add_bits (p+u*n+v*n+n+m*n) m
  have h6 := add_bits (p+u*n+v*n+n+m*n+m) (u*v*n)
  have h7 := add_bits (p+u*n+v*n+n+m*n+m+u*v*n) (u*v)
  have h8 := add_bits (p+u*n+v*n+n+m*n+m+u*v*n+u*v) n
  have := prod_bits u n
  have := prod_bits v n
  have := prod_bits m n
  have := prod_bits (u*v) n
  have := prod_bits u v
  unfold finish
  omega

#print axioms low_space
#print axioms search_space
#print axioms packed_layout
#print axioms packed_bits

end CVPRelease.SparsePairs
