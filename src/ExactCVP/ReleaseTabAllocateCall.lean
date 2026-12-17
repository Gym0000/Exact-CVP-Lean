import ExactCVP.ReleaseTabAllocateStable

/-! Placed execution of the complete selector at the actual return PC
of the allocation code. The intermediate state is part of the witness. -/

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

variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a b z : State} {j L : ℕ}

/-- The general placed selector with its deduplication boundary exposed.
The additional output here uses the ID region left intact by the suffix. -/
theorem select_placed (h : Below D m l xs.length)
    (input : TabSelect.Input (buffers D xs.length l) c X y xs b.mem)
    (rep : Represents c X y A t qSq)
    (live : b.halted = false) (code : At P b.pc (TabSelect.program b.pc))
    (limit : b.pc+441 ≤ L) :
    let W := window D.free m l xs.length (dataWidth c X y xs)
    let k := (distinct xs).length
    let r := (answer c A t qSq xs).length
    ∃ z j, TabSelect.Segment W L TabSelect.selector P b z j
        (TabSelect.ticks m l xs.length (DedupPayload.dataWidth xs.get) k)
        (TabSelect.footprint (buffers D xs.length l) xs.length l k r) ∧
      Selected D c X y A t qSq xs z.mem := by
  have lay := h.layout (dataWidth c X y xs)
  obtain ⟨d, _, _, _, z, i, g, o, _, _, dedup, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, pc, fr, actual, path, done⟩ := TabSelect.pipeline lay input rep live code limit
  have kept := saved_ids h.high (TabSelect.distinct_le xs) fr
  refine ⟨z, _, ⟨actual, path.bound, pc, path.live, path.span⟩,
    done, ?_, done.origins rep dedup.last kept⟩
  intro a
  obtain ⟨p, id, eq, last⟩ := dedup.last.read a
  exact ⟨p, (kept a).trans id, eq, last⟩

/-- Both component executions use a common address and operand allowance. -/
structure Call (P : Program) (D : Bases) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (A : Basis m l) (t : Fin m → ℚ) (qSq : ℚ) (xs : List (Coeff l))
    (a b z : State) (j : ℕ) : Prop where
  setup : TabSelect.Segment (window D.free m l xs.length (dataWidth c X y xs)) (a.pc+461)
    prepare P a b 20 20 prepWrites
  ready : TabSelect.Input (buffers D xs.length l) c X y xs b.mem
  free : b.mem 113 = (top D.free xs.length l : ℤ)
  product : b.mem 213 = ((xs.length*l : ℕ) : ℤ)
  site : At P b.pc (TabSelect.program b.pc)
  suffix : TabSelect.Segment (window D.free m l xs.length (dataWidth c X y xs)) (a.pc+461)
    TabSelect.selector P b z j
    (TabSelect.ticks m l xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
    (TabSelect.footprint (buffers D xs.length l) xs.length l (distinct xs).length
      (answer c A t qSq xs).length)
  selected : Selected D c X y A t qSq xs z.mem

theorem call (h : Below D m l xs.length) (input : Input D c X y xs a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    ∃ b z j, Call P D c X y A t qSq xs a b z j := by
  obtain ⟨v, path, ready, free, product⟩ := prepare_exact h input (TabSelect.bounds_data ..)
  obtain ⟨b, head, same⟩ := TabSelect.segment_exact (L := a.pc+461) path le_rfl live
    (sites code).1 (by rw [prepare_size]; omega)
  subst v
  have pc : b.pc = a.pc+20 := head.pc
  have site : At P b.pc (TabSelect.program b.pc) := by rw [pc]; exact (sites code).2
  obtain ⟨z, j, tail, done⟩ := select_placed (L := a.pc+461) h ready rep head.live site (by omega)
  exact ⟨b, z, j, head, ready, free, product, site, tail, done⟩

theorem Call.joined (h : Call P D c X y A t qSq xs a b z j) :
    TabSelect.Segment (window D.free m l xs.length (dataWidth c X y xs)) (a.pc+461)
      caller P a z (20+j)
      (ticks m l xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length) :=
  h.setup.seq h.suffix

theorem Call.boundary (h : Call P D c X y A t qSq xs a b z j) :
    run P 20 a = PMF.pure b ∧ b.pc = a.pc+20 ∧ b.halted = false ∧
    run P j b = PMF.pure z ∧ z.pc = b.pc+441 ∧ z.halted = false ∧
    run P (20+j) a = PMF.pure z ∧ z.pc = a.pc+461 :=
  ⟨h.setup.span.run, h.setup.pc, h.setup.live, h.suffix.span.run, h.suffix.pc, h.suffix.live,
    h.joined.span.run, h.joined.pc⟩

theorem Call.frontier (h : Call P D c X y A t qSq xs a b z j) (hi : 265 ≤ D.free) :
    z.mem 113 = (top D.free xs.length l : ℤ) :=
  (selector_free hi h.suffix.actual.frame).trans h.free

#print axioms select_placed
#print axioms call
#print axioms Call.joined
#print axioms Call.boundary
#print axioms Call.frontier

end CVPRelease.TabAllocate
