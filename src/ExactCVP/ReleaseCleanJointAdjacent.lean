import ExactCVP.ReleaseCleanJointPlaced

/-! # Consecutive allocation with a logarithmic address budget -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

open Represent (Phase phase_run phase_exact)
open Chunks (Follows)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst L i d : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y z : CPU} {P : Prog}

variable {p : ℕ}

/-- Keep the original Represent layout and append a score vector, an ID
vector and a dense output. The five scalar parameters are unchanged. -/
def adjacent (c : Params) (p u m n : ℕ) : Params :=
  let a := Represent.endpoint p u m n
  {c with scores := a, ids := a+u}

def dest (p u m n : ℕ) := Represent.endpoint p u m n + u + u
def endpoint (p u m n : ℕ) := dest p u m n + u*n

def window (c : Params) (p u m n w : ℕ) :=
  WinnerRAM.window (endpoint p u m n) (width c w m n)

theorem early_bounds {i : ℕ}
    (hi : i ∈ earlier (Represent.adjacent p u m n) u m n) :
    p ≤ i ∧ i < Represent.endpoint p u m n := by
  simp only [earlier, Represent.sources, Represent.scratch, Represent.adjacent,
    ParityKeys.adjacent, WinnerRAM.adjacent, ParityKeys.endpoint,
    Finset.mem_union, mem_rg, WinnerRAM.mem_buffers, WinnerRAM.mem_tables] at hi
  unfold Represent.endpoint ParityKeys.endpoint
  omega

theorem spare_bounds {i : ℕ}
    (hi : i ∈ spare (adjacent c p u m n) (dest p u m n) u n) :
    Represent.endpoint p u m n ≤ i ∧ i < endpoint p u m n := by
  simp only [spare, adjacent, dest, Finset.mem_union, mem_rg] at hi
  unfold endpoint dest
  omega

theorem adjacent_layout (high : 258 ≤ p) (bound : endpoint p u m n ≤ W.hi) :
    Layout W (Represent.adjacent p u m n) (adjacent c p u m n) (dest p u m n) u m n := by
  unfold endpoint dest at bound
  refine ⟨Represent.adjacent_layout high (by omega), ?_, ?_, ?_, ?_, bound⟩
  · constructor <;> simp only [adjacent, dest, Represent.adjacent, Represent.endpoint,
      ParityKeys.endpoint, Finset.disjoint_left, mem_rg]
    all_goals intros; omega
  · exact Finset.disjoint_left.mpr fun _ old new =>
      (Nat.not_lt_of_le (spare_bounds new).1) (early_bounds old).2
  · simp only [adjacent]; omega
  · simp only [adjacent]; omega

private theorem sum_bits (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have h := bits_add_bound (a : ℤ) (b : ℤ) (L := max a.size b.size)
    (le_max_left ..) (le_max_right ..)
  rw [← Int.natCast_add] at h
  exact h

theorem endpoint_bits (p u m n : ℕ) :
    (endpoint p u m n).size ≤ p.size + m.size + n.size + u.size + n + 12 := by
  have prod : (u*n).size ≤ u.size + n.size := by
    have h := bits_mul_bound (u : ℤ) (n : ℤ)
    rw [← Int.natCast_mul] at h
    exact h
  have := Represent.endpoint_bits p u m n
  have := sum_bits (Represent.endpoint p u m n) u
  have := sum_bits (Represent.endpoint p u m n + u) u
  unfold endpoint dest
  exact (sum_bits ..).trans (by omega)

def addressBudget (p u m n L : ℕ) :=
  p.size + m.size + n.size + u.size + n + L.size + 12

theorem window_bits (c : Params) (p u m n w L : ℕ) :
    (max (window c p u m n w).hi L).size ≤ addressBudget p u m n L := by
  change (max (endpoint p u m n) L).size ≤ _
  have := endpoint_bits p u m n
  unfold addressBudget
  rcases max_choice (endpoint p u m n) L with h | h <;> rw [h] <;> omega

/-- The adjacent instance needs no width or PC bound from the caller.
The same explicit bound covers empty inputs and zero-dimensional rows. -/
theorem adjacent_placed (high : 258 ≤ p)
    (input : Input (Represent.adjacent p xs.length m n) (adjacent c p xs.length m n)
      (dest p xs.length m n) X V xs s.mem)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let B := Represent.adjacent p xs.length m n
    let w := Represent.dataWidth s.mem B xs.length m n
    let W := window c p xs.length m n w
    let D := addressBudget p xs.length m n (s.pc+320)
    ∃ z k, Placed W (s.pc+320) B (adjacent c p xs.length m n) (dest p xs.length m n)
        A t X V xs P s z k ∧
      TrimRAM.readRows n z.mem = answer c A t xs ∧
      z.time ≤ s.time + timeBound c xs.length m n (width c w m n) D ∧
      ∀ j ≤ k, ∀ v ∈ (execute P j s).support, ∀ r, 256 < r →
        (r < p ∨ endpoint p xs.length m n ≤ r) → v.mem r = s.mem r := by
  let w := Represent.dataWidth s.mem (Represent.adjacent p xs.length m n) xs.length m n
  have l := adjacent_layout (c := c) (u := xs.length) (m := m) (n := n)
    (W := window c p xs.length m n w) high le_rfl
  obtain ⟨z, k, h⟩ := placed l input input.original.fits le_rfl scale qpos live code le_rfl
  refine ⟨z, k, h, h.result.trimmed.read, h.charge (window_bits ..), ?_⟩
  intro j hj v hv r hr away
  apply (h.every j hj v hv).other r hr
  · intro mem
    have := early_bounds mem
    unfold endpoint dest at away
    omega
  · intro mem
    have := spare_bounds mem
    have start : p ≤ Represent.endpoint p xs.length m n := by
      unfold Represent.endpoint ParityKeys.endpoint
      omega
    omega

#print axioms adjacent
#print axioms window
#print axioms adjacent_layout
#print axioms endpoint_bits
#print axioms window_bits
#print axioms adjacent_placed

end CVPRelease.CleanJoint
