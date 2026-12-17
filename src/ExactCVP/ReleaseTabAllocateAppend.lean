import ExactCVP.ReleaseTabAllocateLink

/-! The 20-instruction final append and the whole 461-instruction caller.
The frontier at the join is derived from the actual peel return. -/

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

open LayerInit (Source)
open AppendRoots (Controller cursor RoomFor)
open PeelRAM (bottom)

def sources (D : Bases) (m l : ℕ) :=
  rg D.matrix (m*l) ∪ rg D.target m

/-- Only the new append slice must avoid the two retained arrays.
This condition belongs to the producer, not to the selection entry. -/
def Apart (D : Bases) (m l start stop : ℕ) : Prop :=
  ∀ q ∈ sources D m l, q < start ∨ stop ≤ q

/-- Data available before the producer starts. Its occupied portion
ends by the indicated bound. No instruction reads that bound here. -/
structure Retained {m l : ℕ} (D : Bases) (c : Scalars) (X : IntTable m l)
    (y : Fin m → ℤ) (s : Memory) : Prop where
  durable : Durable D c m l s
  matrix : TableAt s D.matrix X
  target : RowAt s D.target y
  rawHigh : 265 ≤ D.raw
  matrixHigh : 265 ≤ D.matrix
  targetHigh : 265 ≤ D.target
  matrixEnd : D.matrix + m*l ≤ D.free
  targetEnd : D.target + m ≤ D.free

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a b z : State} {i j F : ℕ}

theorem Retained.bounds (h : Retained D c X y s) {q : ℕ} (hq : q ∈ sources D m l) :
    256 < q ∧ q < D.free := by
  have := h.matrixHigh
  have := h.targetHigh
  have := h.matrixEnd
  have := h.targetEnd
  simp only [sources, Finset.mem_union, mem_rg] at hq
  omega

theorem Retained.keep (h : Retained D c X y s) (le : D.free ≤ F)
    (regs : ∀ q, 140 ≤ q → q ≤ 199 → v q = s q)
    (data : ∀ q ∈ sources D m l, v q = s q) :
    Retained { D with free := F } c X y v := by
  refine ⟨(h.durable.keep (fun i lo up => regs i lo (by omega))).change_free _,
    ?_, ?_, h.rawHigh, h.matrixHigh, h.targetHigh, h.matrixEnd.trans le, h.targetEnd.trans le⟩
  · intro i d
    exact (data _ (Finset.mem_union_left _ (Edge.row_mem D.matrix i d))).trans (h.matrix i d)
  · intro i
    exact (data (D.target+i.val) (Finset.mem_union_right _ (mem_rg.mpr (by omega)))).trans
      (h.target i)

theorem Retained.below (h : Retained D c X y s) (bound : cursor D.raw xs ≤ D.free) :
    Below D m l xs.length :=
  ⟨h.rawHigh, h.matrixHigh, h.targetHigh, bound, h.matrixEnd, h.targetEnd⟩

theorem Retained.input (h : Retained D c X y s) (ctrl : Controller D.raw 0 xs s)
    (free : s 113 = (D.free : ℤ)) : Input D c X y xs s :=
  of_controller ctrl h.durable free h.matrix h.target

variable {src : Source} {B base left : ℕ} {prior : List (Coeff src.n)}
    {X : IntTable m src.n} {A : Basis m src.n}

/-- The collector leaves 113 pointing to the beginning of the now
disposable root pass. It does not need to copy the larger value in 115. -/
theorem collector_free (o : PeelRAM.Output src B a.mem)
    (r : AppendRoots.Physical P src B base left prior a b) :
    b.mem 113 = ((bottom src).p : ℤ) := by
  have keep := r.registers (y := b) le_rfl (by rw [r.returned.span.run]; simp)
    (q := 113) (by decide) (by decide) (by decide) (by decide)
  exact keep.trans o.header.input.free

theorem append_bank (hi : 265 ≤ base) (q : ℕ) (lo : 140 ≤ q) (up : q ≤ 199) :
    q ∉ AppendRoots.footprint src B base prior := by
  rw [AppendRoots.footprint, AppendRoots.mem_writes, cursor]
  omega

/-- A genuine last append, immediately followed by setup and selection.
The result is for the concatenation with repetitions, before any deduplication. -/
theorem append_placed (o : PeelRAM.Output src B a.mem)
    (ctrl : Controller D.raw 1 prior a.mem) (room : RoomFor src B D.raw prior)
    (data : Retained D c X y a.mem) (frontier : D.free = (bottom src).p)
    (apart : Apart D m src.n (cursor D.raw prior) (cursor D.raw (prior++PeelRAM.answer src B)))
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (appendProgram a.pc)) :
    let xs := prior ++ PeelRAM.answer src B
    let n := AppendRoots.ticks (AppendRoots.words src B)
    let U := AppendRoots.window src B prior.length 0
    let E := AppendRoots.footprint src B D.raw prior
    ∃ b z j, AppendRoots.Physical P src B D.raw 0 prior a b ∧
      Linked AppendRoots.program U E P D c X y A t qSq xs a b z n j ∧
      z.pc = a.pc+481 ∧ TrimRAM.readRows src.n z.mem = select (score A t) (margin c.n₀ qSq) xs ∧
      (∀ f ≤ n+j, ∀ v ∈ (run P f a).support, ∀ q, 140 ≤ q → q ≤ 199 → v.mem q = a.mem q) ∧
      z.time ≤ a.time + (AppendRoots.timeBound src B prior.length 0 a.pc +
        timeBound D.free (a.pc+20) m src.n xs.length (dataWidth c X y xs)) := by
  obtain ⟨b, copy⟩ := AppendRoots.placed (left := 0) o ctrl room live code.first
  have path := copy.trace.toExactRun
  have bank := append_bank (src := src) (B := B) (prior := prior) data.rawHigh
  have saved : Retained D c X y b.mem := by
    apply data.keep le_rfl (fun q lo up => path.frame _ (bank q lo up))
    intro q hq
    have sep := apart q hq
    rw [AppendRoots.cursor_append] at sep
    exact AppendRoots.outside path.frame (data.bounds hq).1 sep
  have ok := saved.below (room.endPtr.trans ((PeelRAM.descend_ptr src src.j).trans_eq frontier.symm))
  have free : b.mem 113 = (D.free : ℤ) := by rw [frontier]; exact collector_free o copy
  have ready := copy.returned.value.controller
  obtain ⟨z, j, joined⟩ := link ok ready (saved.input ready free) rep path copy.returned.span.run
    copy.returned.pc live copy.returned.live AppendRoots.clean code
  exact ⟨b, z, j, copy, joined, joined.pc, joined.select.value.read,
    joined.durable ok.high bank, joined.time copy.time⟩

#print axioms collector_free
#print axioms append_bank
#print axioms append_placed

end CVPRelease.TabAllocate
