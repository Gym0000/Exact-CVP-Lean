import ExactCVP.ReleaseTabAllocateCall

/-! A single witness for the returning machine call, all prefix guarantees,
and the real instruction-by-instruction bill. -/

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

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {m l u w : ℕ} {D : Bases} {c : Scalars} {s v : Memory}
    {X : IntTable m l} {y : Fin m → ℤ} {xs : List (Coeff l)}
    {A : Basis m l} {t : Fin m → ℚ} {qSq : ℚ}

variable {P : Program} {a b z : State} {i j k r : ℕ}

def next (D : Bases) (u l : ℕ) : Bases := { D with free := top D.free u l }

theorem Durable.change_free (h : Durable D c m l s) (F : ℕ) :
    Durable { D with free := F } c m l s :=
  ⟨h.ambient, h.stride, h.matrix, h.target, h.rank, h.scale, h.numerator, h.denominator⟩

theorem Below.next (h : Below D m l u) : Below (TabAllocate.next D u l) m l u := by
  have grow : D.free ≤ top D.free u l := by rw [top_eq]; omega
  exact ⟨h.rawHigh, h.matrixHigh, h.targetHigh, h.rawEnd.trans grow, h.matrixEnd.trans grow,
    h.targetEnd.trans grow⟩

theorem Input.keep (input : Input D c X y xs s) (h : Below D m l xs.length)
    (fr : Preserved D.free xs.length l k r s v) (free : v 113 = (top D.free xs.length l : ℤ)) :
    Input (next D xs.length l) c X y xs v := by
  have a := input.ports
  have d := a.durable.keep (fun i lo up => fr.durable i lo (by omega))
  refine ⟨⟨d.change_free _, free,
    (fr.bank _ (by decide) (by decide) (by decide)).trans a.count,
    (fr.bank _ (by decide) (by decide) (by decide)).trans a.raw⟩, ?_, ?_, ?_⟩
  · intro i d
    have pos := mem_rg.mp (Edge.row_mem D.matrix i d)
    exact (fr.before _ (lt_of_lt_of_le (by decide : 256 < 265) (h.matrixHigh.trans pos.1))
      (pos.2.trans_le h.matrixEnd)).trans (input.matrix i d)
  · intro i
    have hi := h.targetHigh
    have up := h.targetEnd
    exact (fr.before (D.target+i.val) (by omega) (by omega)).trans (input.target i)
  · intro i d
    have pos := mem_rg.mp (Edge.row_mem D.raw i d)
    exact (fr.before _ (lt_of_lt_of_le (by decide : 256 < 265) (h.rawHigh.trans pos.1))
      (pos.2.trans_le h.rawEnd)).trans (input.rows i d)

theorem Input.read (input : Input D c X y xs s) : AppendRoots.readback l s = xs := by
  change List.ofFn (Edge.tableView s (s 118).toNat (s 117).toNat l) = xs
  rw [input.ports.raw, input.ports.count, Int.toNat_natCast, Int.toNat_natCast]
  have eq : Edge.tableView s D.raw xs.length l = xs.get := funext fun i => funext (input.rows i)
  rw [eq, List.ofFn_get]

/-- Logical return and published controller, including the original rows. -/
structure Result (D : Bases) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (A : Basis m l) (t : Fin m → ℚ) (qSq : ℚ) (xs : List (Coeff l)) (v : Memory) : Prop
    extends Selected D c X y A t qSq xs v where
  original : Input (next D xs.length l) c X y xs v
  free : v 113 = (top D.free xs.length l : ℤ)
  out : v 218 = (output D.free xs.length l : ℤ)
  count : v 41 = ((answer c A t qSq xs).length : ℤ)
  read : TrimRAM.readRows l v = select (score A t) (margin c.n₀ qSq) xs
  cells : TableAt v (output D.free xs.length l) (answer c A t qSq xs).get

/-- Every quantitative and functional fact below concerns the same return
state and the same actual number of ticks. -/
structure Execution (P : Program) (D : Bases) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (A : Basis m l) (t : Fin m → ℚ) (qSq : ℚ) (xs : List (Coeff l))
    (a z : State) (j : ℕ) : Prop where
  call : ∃ b i, j = 20+i ∧ Call P D c X y A t qSq xs a b z i
  actual : Edge.ExactRun (window D.free m l xs.length (dataWidth c X y xs)) caller a.mem z.mem j
    (footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)
  path : TabSelect.Charged (top D.free xs.length l) (a.pc+461) m l xs.length (dataWidth c X y xs)
    (rate m l (dataWidth c X y xs) xs.length.size) caller P a z j
    (ticks m l xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
    (footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)
  bill : DenomRAM.Billed P a z j
  value : Result D c X y A t qSq xs z.mem
  saved : ∀ i ≤ j, ∀ v ∈ (run P i a).support, Preserved D.free xs.length l
    (distinct xs).length (answer c A t qSq xs).length a.mem v.mem

theorem placed (h : Below D m l xs.length) (input : Input D c X y xs a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    ∃ z j, Execution P D c X y A t qSq xs a z j := by
  obtain ⟨b, z, i, step⟩ := call h input rep live code
  have fit := TabSelect.bounds_data c X y xs
  have hk := TabSelect.distinct_le xs
  have hr := TabSelect.answer_le c A t qSq xs
  have cap := ticks_le m l hk (DedupPayload.dataWidth_le_iff.mpr fit.rows)
  have path := step.joined.charged cap live code
  have free := step.frontier h.high
  have done := step.selected.result
  have old := input.keep h (preserved h.high hk hr path.frame) free
  exact ⟨z, 20+i, ⟨b, i, rfl, step⟩, step.joined.actual, path,
    QueryRAM.billed step.joined.actual clean live code path.path path.live,
    ⟨step.selected, old, free, done.physical.input.dest, done.length, done.read, done.dense⟩,
    fun j le v hv => preserved h.high hk hr (path.prefixFrame j le v hv)⟩

namespace Execution

variable (e : Execution P D c X y A t qSq xs a z j)
include e

theorem runs :
    Runs (window D.free m l xs.length (dataWidth c X y xs)) caller a.mem j
      (footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)
      (fun v => v = z.mem ∧ Result D c X y A t qSq xs v) :=
  e.actual.runs ⟨rfl, e.value⟩

theorem time : z.time ≤ a.time + timeBound D.free a.pc m l xs.length (dataWidth c X y xs) :=
  (limits e.path).2.1

theorem local_run : FlagImage.Local P a z (timeBound D.free a.pc m l xs.length (dataWidth c X y xs)) :=
  (limits e.path).2.2

theorem words : PrefixBounds P a j (top D.free xs.length l)
    (wordLimit D.free a.pc m l xs.length (dataWidth c X y xs)) :=
  (limits e.path).1

theorem returned : z.pc = a.pc+461 ∧ z.halted = false ∧ run P j a = PMF.pure z :=
  ⟨e.path.pc, e.path.live, e.path.path⟩

theorem physical : TrimRAM.readRows l z.mem =
    select (score A t) (margin c.n₀ qSq) (AppendRoots.readback l z.mem) := by
  rw [e.value.original.read, e.value.read]

end Execution

/-- Host-independent compositional interface. No caller bound on a pointer,
other than the placement of the three sources below F, is needed. -/
theorem allocate_run (h : Below D m l xs.length) (input : Input D c X y xs s)
    (rep : Represents c X y A t qSq) :
    Runs (window D.free m l xs.length (dataWidth c X y xs)) caller s
      (ticks m l xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (footprint D xs.length l (distinct xs).length (answer c A t qSq xs).length)
      (Result D c X y A t qSq xs) := by
  let a : State := ⟨0, s, false, 0, 0⟩
  obtain ⟨z, j, e⟩ := placed (a := a) h input rep rfl (At.self (program 0))
  exact e.runs.mono (Finset.Subset.refl _) e.path.bound fun _ _ x => x.2

#print axioms next
#print axioms Input.keep
#print axioms placed
#print axioms Execution.runs
#print axioms Execution.time
#print axioms Execution.physical
#print axioms allocate_run

end CVPRelease.TabAllocate
