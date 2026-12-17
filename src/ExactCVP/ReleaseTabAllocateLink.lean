import ExactCVP.ReleaseTabAllocateMemory

/-! Combining a real producer with the selection call without resetting
the PC, the clock or any part of the machine memory. -/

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

open RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

def appendText : Text := .seq AppendRoots.program caller
def appendProgram (pc : ℕ) : Program := fragment ctl (lowered appendText) pc
def forestText : Text := .seq AppendRoots.Forest.loop caller
def forestProgram (pc : ℕ) : Program := fragment ctl (lowered forestText) pc

theorem append_clean : coinFree (lowered appendText) = true :=
  coinFree_seq AppendRoots.clean clean

theorem forest_clean : coinFree (lowered forestText) = true :=
  coinFree_seq AppendRoots.Forest.clean clean

theorem append_size : (lowered appendText).size = 481 := rfl
theorem forest_size : (lowered forestText).size = 1454 := rfl

def common (U V : Window) : Window := ⟨258, max U.hi V.hi, max U.width V.width, by decide⟩

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a b z : State} {i j : ℕ} {T : Text} {U : Window} {E : Finset ℕ}

/-- The prefix is kept at its own exact duration and price. Only the
composable window needs to take the maximum of the two envelopes. -/
structure Linked (T : Text) (U : Window) (E : Finset ℕ) (P : Program)
    (D : Bases) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (A : Basis m l) (t : Fin m → ℚ) (qSq : ℚ) (xs : List (Coeff l))
    (a b z : State) (i j : ℕ) : Prop where
  prior : run P i a = PMF.pure b
  site : b.pc = a.pc + (lowered T).size
  select : Execution P D c X y A t qSq xs b z j
  ctrl : AppendRoots.Controller D.raw 0 xs z.mem
  path : Edge.ExactRun (common U (window D.free m l xs.length (dataWidth c X y xs)))
    (.seq T caller) a.mem z.mem (i+j)
    (E ∪ footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)
  run : LinftySVP.Algorithm.run P (i+j) a = PMF.pure z
  pc : z.pc = a.pc + (lowered T).size + 461
  bill : DenomRAM.Billed P a z (i+j)
  writes : WritePrefix P a (i+j)
    (E ∪ footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)

theorem link (h : Below D m l xs.length) (ctrl : AppendRoots.Controller D.raw 0 xs b.mem)
    (input : Input D c X y xs b.mem) (rep : Represents c X y A t qSq)
    (path : Edge.ExactRun U T a.mem b.mem i E) (law : run P i a = PMF.pure b)
    (pc : b.pc = a.pc + (lowered T).size) (live : a.halted = false) (on : b.halted = false)
    (ordinary : coinFree (lowered T) = true)
    (code : At P a.pc (fragment ctl (lowered (.seq T caller)) a.pc)) :
    ∃ z j, Linked T U E P D c X y A t qSq xs a b z i j := by
  have site : At P b.pc (program b.pc) := by rw [pc]; exact code.second
  obtain ⟨z, j, e⟩ := placed h input rep on site
  let W := common U (window D.free m l xs.length (dataWidth c X y xs))
  have first := PeelRAM.widen (W := W) path (le_max_left ..) (le_max_left ..)
  have last := PeelRAM.widen (W := W) e.actual (le_max_right ..) (le_max_right ..)
  have both := ExactRun.join first last
  have full := LayerJoin.follow law e.path.path
  have kept := e.controller h ctrl (b := z) le_rfl (by rw [e.path.path]; simp)
  exact ⟨z, j, law, pc, e, kept, both, full, e.returned.1.trans (congrArg (· + 461) pc),
    QueryRAM.billed both (coinFree_seq ordinary clean) live code full e.path.live,
    both.writes P a rfl live code⟩

namespace Linked

variable (h : Linked T U E P D c X y A t qSq xs a b z i j)
include h

theorem runs :
    Runs (common U (window D.free m l xs.length (dataWidth c X y xs)))
      (.seq T caller) a.mem (i+j)
      (E ∪ footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)
      (fun v => v = z.mem ∧ AppendRoots.Controller D.raw 0 xs v ∧ Result D c X y A t qSq xs v) :=
  h.path.runs ⟨rfl, h.ctrl, h.select.value⟩

theorem time {price : ℕ} (paid : b.time ≤ a.time + price) :
    z.time ≤ a.time + (price + timeBound D.free (a.pc+(lowered T).size)
      m l xs.length (dataWidth c X y xs)) := by
  rw [← h.site, ← Nat.add_assoc]
  exact h.select.time.trans (Nat.add_le_add_right paid _)

theorem durable (high : 265 ≤ D.free) (keep : ∀ q, 140 ≤ q → q ≤ 199 → q ∉ E) :
    ∀ n ≤ i+j, ∀ v ∈ (LinftySVP.Algorithm.run P n a).support,
      ∀ q, 140 ≤ q → q ≤ 199 → v.mem q = a.mem q := by
  intro n le v mem q lo up
  have fr := h.writes.frame n le v mem
  apply fr
  rw [Finset.mem_union, not_or]
  refine ⟨keep q lo up, fun hit => ?_⟩
  have r := location (TabSelect.distinct_le xs) (TabSelect.answer_le ..) hit
  have low := r.resolve_right (by omega)
  rcases Finset.mem_union.mp low with pre | sel
  · rw [mem_prepWrites] at pre
    omega
  · have := selector_gap sel
    omega

end Linked

#print axioms appendText
#print axioms appendProgram
#print axioms forestText
#print axioms forestProgram
#print axioms common
#print axioms link
#print axioms Linked.runs
#print axioms Linked.time
#print axioms Linked.durable

end CVPRelease.TabAllocate
