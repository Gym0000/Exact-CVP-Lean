import ExactCVP.ReleaseRepresentPlaced

/-! # A concrete adjacent layout and its address and payload widths -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount
open LinftySVP.Algorithm.Structured renaming At → AtPC
open Split (IntTable)

variable {m n u p L w : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s : CPU} {P : Prog} {v : Mem}
  {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

/-- Consecutive matrix, target, source, all parity buffers and dense output. -/
def adjacent (p u m n : ℕ) : Bases :=
  let r := p+m*n+m
  ⟨p, p+m*n, r, ParityKeys.adjacent r u n, ParityKeys.endpoint r u n⟩

def endpoint (p u m n : ℕ) := ParityKeys.endpoint (p+m*n+m) u n + u*n

theorem adjacent_layout (high : 258 ≤ p) (bound : endpoint p u m n ≤ W.hi) :
    Layout W (adjacent p u m n) u m n := by
  unfold endpoint at bound
  have parity := ParityKeys.adjacent_layout (W := W) (p := p+m*n+m) (u := u) (n := n)
    (by omega) ((Nat.le_add_right ..).trans bound)
  unfold ParityKeys.endpoint at bound
  refine ⟨?_, parity, ?_, ?_, ?_⟩
  · constructor <;>
      simp only [adjacent, ParityKeys.adjacent, WinnerRAM.adjacent, Finset.disjoint_left, mem_rg]
    all_goals intros; omega
  · exact ⟨by simp only [adjacent, ParityKeys.endpoint]; omega, bound⟩
  · simp only [sources, scratch, adjacent, ParityKeys.adjacent, WinnerRAM.adjacent,
      ParityKeys.endpoint, Finset.disjoint_left, Finset.mem_union, WinnerRAM.mem_buffers,
      WinnerRAM.mem_tables, mem_rg]
    intros
    omega
  · simp only [scratch, adjacent, ParityKeys.adjacent, WinnerRAM.adjacent, ParityKeys.endpoint,
      Finset.disjoint_left, Finset.mem_union, WinnerRAM.mem_buffers, WinnerRAM.mem_tables, mem_rg]
    intros
    omega

private theorem sum_bits (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have h := bits_add_bound (a : ℤ) (b : ℤ) (L := max a.size b.size)
    (le_max_left ..) (le_max_right ..)
  rw [← Int.natCast_add] at h
  exact h

private theorem prod_bits (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  have h := bits_mul_bound (a : ℤ) (b : ℤ)
  rw [← Int.natCast_mul] at h
  exact h

/-- The sparse capacity contributes only linearly in n to address width. -/
theorem endpoint_bits (p u m n : ℕ) :
    (endpoint p u m n).size ≤ p.size + m.size + n.size + u.size + n + 9 := by
  have h₁ := prod_bits m n
  have h₂ := sum_bits p (m*n)
  have h₃ := sum_bits (p+m*n) m
  have h₄ := ParityKeys.endpoint_bits (p+m*n+m) u n
  have h₅ := prod_bits u n
  unfold endpoint
  exact (sum_bits ..).trans (by omega)

def addressBudget (p u m n L : ℕ) :=
  p.size + m.size + n.size + u.size + n + L.size + 9

def window (p u m n w : ℕ) :=
  WinnerRAM.window (endpoint p u m n) (ScoreRAM.scoreWidth w m n)

theorem window_bits (p u m n w L : ℕ) :
    (max (window p u m n w).hi L).size ≤ addressBudget p u m n L := by
  change (max (endpoint p u m n) L).size ≤ _
  unfold addressBudget
  have := endpoint_bits p u m n
  rcases max_choice (endpoint p u m n) L with eq | eq <;> rw [eq] <;> omega

theorem word_bits (p u m n w L : ℕ) :
    ((window p u m n w).env L).width ≤
      4*w + 2*n.size + m.size + addressBudget p u m n L + 4 := by
  change ScoreRAM.scoreWidth w m n + (max (window p u m n w).hi L).size + 2 ≤ _
  have := window_bits p u m n w L
  unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth
  omega

/-- The proof measures the original three arrays only. The program does
not inspect old scratch words or need this bound as an argument. -/
noncomputable def dataWidth (v : Mem) (B : Bases) (u m n : ℕ) :=
  (sources B u m n).sup fun a => bitCount (v a)

theorem Input.fits (h : Input B X V xs v) : Fits (dataWidth v B xs.length m n) X V xs := by
  have le {a : ℕ} (mem : a ∈ sources B xs.length m n) :
      bitCount (v a) ≤ dataWidth v B xs.length m n :=
    Finset.le_sup (f := fun j => bitCount (v j)) mem
  constructor
  · intro i j
    rw [← h.table.xs i j]
    exact le (Finset.mem_union_left _ (Finset.mem_union_left _ (Edge.row_mem B.matrix i j)))
  · intro i
    rw [← h.table.vs i]
    exact le (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_rg.mpr (by omega))))
  · intro i j
    rw [← h.table.zs i j]
    exact le (Finset.mem_union_right _ (Edge.row_mem B.source i j))

/-- No separate width, window, workspace initialization or code limit
premise is needed when using the adjacent layout. -/
theorem adjacent_placed (high : 258 ≤ p) (input : Input (adjacent p xs.length m n) X V xs s.mem)
    (scale : Scaled A t e X V) (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let B := adjacent p xs.length m n
    let w := dataWidth s.mem B xs.length m n
    let W := window p xs.length m n w
    let d := addressBudget p xs.length m n (s.pc+195)
    ∃ z k, Placed W B A t X V xs (s.pc+195) P s z k ∧
      z.pc = s.pc+195 ∧ z.mem 22 = ((CleanList.representatives A t xs).length : ℤ) ∧
      List.ofFn (Edge.tableView z.mem B.dest (z.mem 22).toNat n) = CleanList.representatives A t xs ∧
      k ≤ (xs.length+1)*rate m n ∧
      z.time ≤ s.time + timeBound xs.length m n (ScoreRAM.scoreWidth w m n) d := by
  let w := dataWidth s.mem (adjacent p xs.length m n) xs.length m n
  have lay : Layout (window p xs.length m n w) (adjacent p xs.length m n) xs.length m n :=
    adjacent_layout high le_rfl
  obtain ⟨z, k, h⟩ := placed lay input input.fits le_rfl scale live code le_rfl
  exact ⟨z, k, h, h.path.pc, h.result.rows.count, h.result.view, h.tick_bound.trans (ticks_le ..),
    h.charge (window_bits ..)⟩

#print axioms adjacent
#print axioms endpoint
#print axioms addressBudget
#print axioms window
#print axioms adjacent_layout
#print axioms endpoint_bits
#print axioms window_bits
#print axioms word_bits
#print axioms Input.fits
#print axioms adjacent_placed

end CVPRelease.Represent
