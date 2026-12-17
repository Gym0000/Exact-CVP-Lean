import ExactCVP.ReleaseTabAllocateWords

/-! Additive sparse-space and peak bounds allowing a dirty initial heap. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LinftySVP.Algorithm (space)

def extraSpace (F pc m l u w k r : ℕ) :=
  (62 + 3*u + k*l + r*l) * (address F pc l u + transient F pc m l u w + 1)

theorem extraSpace_bound (F pc m l w : ℕ) {u k r : ℕ} (hk : k ≤ u) (hr : r ≤ u) :
    extraSpace F pc m l u w k r ≤
      (62 + capacity u l) * (address F pc l u + transient F pc m l u w + 1) := by
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul_right l hk
  have := Nat.mul_le_mul_right l hr
  rw [capacity, Nat.mul_add, Nat.mul_left_comm u 2, Nat.mul_comm u 3]
  omega

structure SpaceTrace (P : Program) (a : State) (j F m l u w k r : ℕ) : Prop where
  words : TabSelect.WordTrace P a j (transient F a.pc m l u w)
  sparse : ∀ i ≤ j, ∀ v ∈ (run P i a).support,
    space v.mem ≤ space a.mem + extraSpace F a.pc m l u w k r ∧
    v.peak ≤ max a.peak (space a.mem + extraSpace F a.pc m l u w k r)

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a z : State} {j : ℕ}

theorem Execution.spaceTrace (e : Execution P D c X y A t qSq xs a z j)
    (h : Below D m l xs.length) (rep : Represents c X y A t qSq)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    SpaceTrace P a j D.free m l xs.length (dataWidth c X y xs)
      (distinct xs).length (answer c A t qSq xs).length := by
  obtain ⟨b, n, rfl, entry⟩ := e.call
  have trace := entry.trace h rep live code
  have high := h.high
  have hk := TabSelect.distinct_le xs
  have hr := TabSelect.answer_le c A t qSq xs
  have cap : ∀ i ∈ footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length,
      i ≤ top D.free xs.length l := by
    intro i mem
    rcases location hk hr mem with low | buf
    · have := regs_low low
      rw [top_eq]
      omega
    · exact buf.2.le
  have adr : addressBits (top D.free xs.length l) ≤ address D.free a.pc l xs.length :=
    (Nat.size_le_size (le_max_left ..)).trans (address_bound ..)
  refine ⟨trace, fun i le v mem => ?_⟩
  have used := trace.storage e.path.writes cap le mem
  have peak := trace.peak e.path.writes cap le mem
  rw [footprint_card high hk] at used peak
  have field := Nat.add_le_add_right (Nat.add_le_add_right adr
    (transient D.free a.pc m l xs.length (dataWidth c X y xs))) 1
  have bound := Nat.add_le_add_left (Nat.mul_le_mul_left
    (62+3*xs.length+(distinct xs).length*l+(answer c A t qSq xs).length*l) field) (space a.mem)
  exact ⟨used.trans bound, peak.trans (max_le_max_left _ bound)⟩

#print axioms extraSpace
#print axioms extraSpace_bound
#print axioms Execution.spaceTrace

end CVPRelease.TabAllocate
