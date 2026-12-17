import ExactCVP.ReleaseFlow

/-!
# Local proof obligations for embedding a standalone program

The state projection retains the original guest counters. The host has
its own physical counters, PC and write journal. The length-16 layout is
static. Execution need not take 16 steps in every block.
-/

namespace CVPRelease.Simulation
open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Flow

def stride : ℕ := 16
def boundary (base i : ℕ) := base + stride * i
def location (base : ℕ) (G : Program) (pc : ℕ) := boundary base (min pc G.length)
def price (F base n j : ℕ) : ℕ :=
  4096 * (1 + addressBits F + addressBits (boundary base n) + addressBits j)

theorem price_mono (F base n : ℕ) {i j : ℕ} (h : i ≤ j) :
    price F base n i ≤ price F base n j := by
  unfold price addressBits FasterSVP.RAM.bitsN
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.size_le_size h) _)

structure Mark where
  guest : State
  journal : List ℕ

def Mark.pc (z : Mark) (base : ℕ) (G : Program) : ℕ :=
  if z.guest.halted then boundary base G.length else location base G z.guest.pc

def result (x : Exit Mark) : State := x.value.guest

structure Inv (G : Program) (base F : ℕ) (z : Mark) (s : State) : Prop where
  high : 257 ≤ F
  live : s.halted = false
  pc : s.pc = z.pc base G
  regs : Regs F z.journal.length s.mem
  image : Image F z.guest.mem z.journal s.mem

/-- Potential includes repeated writes. It pays for the later cleanup. -/
def potential (F : ℕ) (z : Mark) (s : State) : ℕ :=
  s.time + logBits F z.journal

structure Span (G : Program) (base F : ℕ) (z : Mark) (s : State) (k : ℕ)
    (x : Exit Mark) : Prop where
  inv : Inv G base F x.value x.state
  frame : Frame F s.mem x.state.mem
  length : x.value.journal.length ≤ z.journal.length + k
  cost : potential F x.value x.state + 64 * z.guest.time ≤
    potential F z s + 64 * x.value.guest.time + k * price F base G.length (z.journal.length + k)

noncomputable section
def Realizes (H G : Program) (base F : ℕ) (z : Mark) (s : State) (k : ℕ) : Prop :=
  ∃ μ : PMF (Exit Mark), Segment H s (stride*k) μ ∧
    μ.map result = run G k z.guest ∧ ∀ x ∈ μ.support, Span G base F z s k x

def One (H G : Program) (base F : ℕ) : Prop :=
  ∀ z s, Inv G base F z s → Realizes H G base F z s 1

variable {H G : Program} {base F : ℕ} {z : Mark} {s : State} {k l : ℕ}

theorem Span.trans {x y : Exit Mark} (h : Span G base F z s k x)
    (next : Span G base F x.value x.state l y) :
    Span G base F z s (k+l) (Exit.after x.ticks y) := by
  refine ⟨next.inv, h.frame.trans next.frame, ?_, ?_⟩
  · change y.value.journal.length ≤ _
    exact (next.length.trans (Nat.add_le_add_right h.length _)).trans_eq (Nat.add_assoc ..)
  · have h₁ := Nat.mul_le_mul_left k (price_mono F base G.length
      (show z.journal.length+k ≤ z.journal.length+(k+l) by omega))
    have h₂ := Nat.mul_le_mul_left l (price_mono F base G.length
      (show x.value.journal.length+l ≤ z.journal.length+(k+l) by have := h.length; omega))
    have c₁ := h.cost
    have c₂ := next.cost
    simp only [Exit.after, Nat.add_mul]
    exact by omega

theorem first (H : Program) (h : Inv G base F z s) : Realizes H G base F z s 0 := by
  refine ⟨PMF.pure ⟨z, s, 0⟩, by rw [Nat.mul_zero]; exact at_entry H s z, ?_, ?_⟩
  · rw [PMF.pure_map]
    rfl
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact ⟨h, fun _ _ _ => rfl, le_rfl, by simp⟩

theorem Realizes.seq (h : Realizes H G base F z s k)
    (rest : ∀ v u, Inv G base F v u → Realizes H G base F v u l) :
    Realizes H G base F z s (k+l) := by
  classical
  obtain ⟨μ, segment, marginal, post⟩ := h
  have choose (x : Exit Mark) : ∃ ν : PMF (Exit Mark), x ∈ μ.support →
      Segment H x.state (stride*l) ν ∧ ν.map result = run G l x.value.guest ∧
      ∀ y ∈ ν.support, Span G base F x.value x.state l y := by
    by_cases hx : x ∈ μ.support
    · obtain ⟨ν, ok⟩ := rest _ _ (post x hx).inv
      exact ⟨ν, fun _ => ok⟩
    · exact ⟨PMF.pure x, fun h' => False.elim (hx h')⟩
  choose ν hν using choose
  refine ⟨sequence μ ν, ?_, ?_, ?_⟩
  · rw [Nat.mul_add]
    exact segment.seq (fun x hx => (hν x hx).1)
  · rw [run_add, ← marginal, PMF.bind_map, Flow.sequence, PMF.map_bind]
    apply Flow.bind_on
    intro x hx
    rw [PMF.map_comp]
    exact (hν x hx).2.1
  · intro o ho
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
    exact (post x hx).trans ((hν x hx).2.2 y hy)

theorem One.run (h : One H G base F) (init : Inv G base F z s) (k : ℕ) :
    Realizes H G base F z s k := by
  induction k with
  | zero => exact first H init
  | succ k ih => exact ih.seq h

end
end CVPRelease.Simulation
