import ExactCVP.ReleaseAuxFinishLayout

/-! The deterministic continuation installed at the real back-edge exit.
All three published words and the raw controller refer to one return state. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open TabAllocate (top output capacity address wordLimit)
open TabSelect (digits)
open TableRows (distinct)

def caller : Text := .seq restore TabAllocate.caller
def program (pc : ℕ) : Program := fragment ctl (lowered caller) pc
theorem clean : coinFree (lowered caller) = true := coinFree_seq restore_clean TabAllocate.clean
theorem size : (lowered caller).size = 485 := rfl

theorem program_length (pc : ℕ) : (program pc).length = 485 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def rate (m l w b : ℕ) := 24 + TabAllocate.rate m l w b

/-- The cursor and placement occur only through bit lengths. The argument
pc is the address of the first load triple. -/
def clock (G pc m l u w : ℕ) :=
  TabSelect.bitCost m l u w (address G (pc+24) l u) (rate m l w (digits u))

theorem clock_eq (G pc m l u w : ℕ) :
    clock G pc m l u w =
      (u+1) * ((1 + 3*address G (pc+24) l u + (wordLimit G (pc+24) m l u w + 1)^2) *
        (24 + TabAllocate.rate m l w (digits u))) := by
  unfold clock TabSelect.bitCost TabSelect.tickPrice wordLimit rate
  rw [Nat.mul_left_comm]
  rfl

theorem clock_mono {G H u U w W : ℕ} (pc m l : ℕ)
    (hg : G ≤ H) (hu : u ≤ U) (hw : w ≤ W) :
    clock G pc m l u w ≤ clock H pc m l U W := by
  have du := TabAllocate.digits_mono hu
  have col := Nat.mul_le_mul_right l (Nat.add_le_add_right hw 1)
  have ad : address G (pc+24) l u ≤ address H (pc+24) l U := by
    have := TabAllocate.digits_mono hg
    unfold address
    omega
  have word : wordLimit G (pc+24) m l u w ≤ wordLimit H (pc+24) m l U W := by
    unfold wordLimit TabSelect.wordBound
    omega
  have row : 24 + TabAllocate.rate m l w (digits u) ≤ 24 + TabAllocate.rate m l W (digits U) := by
    rw [TabAllocate.rate_eq,TabAllocate.rate_eq]
    omega
  rw [clock_eq,clock_eq]
  exact Nat.mul_le_mul (Nat.add_le_add_right hu 1) (Nat.mul_le_mul
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ad) _)
      (Nat.pow_le_pow_left (Nat.add_le_add_right word 1) 2)) row)

variable {m l : ℕ}

namespace Problem

variable (D : Problem m l) (base G : ℕ) (xs : List (Coeff l))

noncomputable def writes :=
  touched 140 8 ∪ TabAllocate.footprint (D.bases base G) xs.length l
    (distinct xs).length (D.select xs).length

def ticks := 24 + TabAllocate.ticks m l xs.length
  (DedupPayload.dataWidth xs.get) (distinct xs).length

/-- The caller can read the selected rows by the two published ports, or
use the dense memory assertion directly. Original rows are still available. -/
structure Handoff (v : Memory) : Prop where
  value : TabAllocate.Result (D.bases base G) D.c D.X D.y D.A D.t D.qSq xs v
  controller : AppendRoots.Controller base 0 xs v
  count : v 41 = ((D.select xs).length : ℤ)
  ptr : v 218 = (output G xs.length l : ℤ)
  free : v 113 = ((G + capacity xs.length l : ℕ) : ℤ)
  tail : Guest.Clean (G + capacity xs.length l) v
  read : TrimRAM.readRows l v = D.select xs
  cells : TableAt v (output G xs.length l) (D.select xs).get
  ordered : ∀ i j : Fin (D.select xs).length, i < j →
    TabAllocate.origin G xs.length v i.val < TabAllocate.origin G xs.length v j.val

end Problem

variable {P : Program} {t : Batch} {D : Problem m t.n} {old : Memory} {step j : ℕ}
  {xs : List t.Row} {a b z : State}

/-- A trace of the actual call. The first 24 steps restore just the eight
ports. The remaining j steps are an execution of the installed allocator. -/
structure Execution (P : Program) (t : Batch) (D : Problem m t.n)
    (xs : List t.Row) (a b z : State) (j : ℕ) : Prop where
  start : run P 24 a = PMF.pure b
  site : b.pc = a.pc+24
  loaded : TabAllocate.Input (D.bases t.base (cursor a)) D.c D.X D.y xs b.mem
  alloc : TabAllocate.Execution P (D.bases t.base (cursor a)) D.c D.X D.y D.A D.t D.qSq xs b z j
  actual : ExactRun (TabAllocate.window (cursor a) m t.n xs.length (D.width xs))
    caller a.mem z.mem (24+j) (D.writes t.base (cursor a) xs)
  path : TabSelect.Charged (top (cursor a) xs.length t.n) (a.pc+485) m t.n xs.length
    (D.width xs) (rate m t.n (D.width xs) xs.length.size) caller P a z (24+j)
    (Problem.ticks (m := m) xs) (D.writes t.base (cursor a) xs)
  trace : TabSelect.WordTrace P a (24+j)
    (TabAllocate.transient (cursor a) (a.pc+24) m t.n xs.length (D.width xs))
  bill : DenomRAM.Billed P a z (24+j)
  result : D.Handoff t.base (cursor a) xs z.mem

theorem placed (r : ForestLoop.Ready t old step 0 xs a) (record : D.Saved (t.base-8) old)
    (site : At P a.pc (program a.pc)) :
    ∃ b z j, Execution P t D xs a b z j := by
  have h := below r record.toSources
  obtain ⟨v, init, input, ctrl⟩ := refill r record
  obtain ⟨b, first, same⟩ := TabSelect.segment_exact (L := a.pc+485) init.toExactRun le_rfl r.live
    site.first (by rw [restore_size]; omega)
  subst v
  have bp : b.pc = a.pc+24 := first.pc
  have loc : At P b.pc (TabAllocate.program b.pc) := by rw [bp]; exact site.second
  obtain ⟨z,j,e⟩ := TabAllocate.placed h input D.rep first.live loc
  have last := e.path.span
  rw [bp, Nat.add_assoc] at last
  have tail : TabSelect.Segment (TabAllocate.window (cursor a) m t.n xs.length (D.width xs))
      (a.pc+485) TabAllocate.caller P b z j
      (TabAllocate.ticks m t.n xs.length (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (TabAllocate.footprint (D.bases t.base (cursor a)) xs.length t.n
        (distinct xs).length (D.select xs).length) :=
    ⟨e.actual,e.path.bound,e.path.pc,e.path.live,last⟩
  have both := first.seq tail
  have fit := TabSelect.bounds_data D.c D.X D.y xs
  have cap : Problem.ticks (m := m) xs ≤ (xs.length+1)*rate m t.n (D.width xs) xs.length.size := by
    rw [Problem.ticks, rate, Nat.mul_add, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.le_add_left ..) (TabAllocate.ticks_le m t.n
      (TabSelect.distinct_le xs) (DedupPayload.dataWidth_le_iff.mpr fit.rows))
  have charged := both.charged cap r.live site
  have data := TabAllocate.word_bound (cursor a) (a.pc+24) m t.n xs.length (D.width xs)
  have firstWords := init.bounded _ ((width_mono ..).trans data) P a rfl r.live site.first
  have lastWords := (e.spaceTrace h D.rep first.live loc).words
  rw [bp] at lastWords
  have trace := TabAllocate.join_trace first.span.run firstWords lastWords
  have done := e.value
  have keep := e.controller h ctrl (b := z) le_rfl (by rw [e.path.path]; simp)
  refine ⟨b,z,j,first.span.run,bp,input,e,both.actual,charged,trace,
    QueryRAM.billed both.actual clean r.live site charged.path charged.live,
    done,keep,done.count,done.out,?_,?_,done.read,done.cells,done.stable⟩
  · rw [← TabAllocate.top_eq]
    exact done.free
  · intro i hi
    rw [← TabAllocate.top_eq] at hi
    have fr := e.saved _ le_rfl z (by rw [e.path.path]; simp)
    have lo : cursor a ≤ i := by rw [TabAllocate.top_eq] at hi; omega
    have := r.positive
    exact (fr.after i hi).trans ((first.actual.frame i
      (by simp only [touched,Finset.mem_insert,mem_rg]; omega)).trans (r.clean i lo))

namespace Execution

variable (e : Execution P t D xs a b z j)
include e

theorem runs :
    Runs (TabAllocate.window (cursor a) m t.n xs.length (D.width xs)) caller a.mem (24+j)
      (D.writes t.base (cursor a) xs) (fun v => v = z.mem ∧ D.Handoff t.base (cursor a) xs v) :=
  e.actual.runs ⟨rfl,e.result⟩

theorem pc : z.pc = a.pc+485 := e.path.pc

theorem words : PrefixBounds P a (24+j) (top (cursor a) xs.length t.n)
    (wordLimit (cursor a) (a.pc+24) m t.n xs.length (D.width xs)) :=
  e.path.span.prefix.mono le_rfl (TabAllocate.word_bound (cursor a) (a.pc+24) ..)

theorem time : z.time ≤ a.time + clock (cursor a) a.pc m t.n xs.length (D.width xs) := by
  rw [clock, TabSelect.digits_eq]
  exact e.path.cost.trans (Nat.add_le_add_left
    (TabSelect.cost_mono (TabAllocate.address_bound (cursor a) (a.pc+24) ..) ..) _)

theorem ticks_le : 24+j ≤ clock (cursor a) a.pc m t.n xs.length (D.width xs) := by
  refine e.path.steps.trans ?_
  rw [clock, TabSelect.digits_eq, TabSelect.bitCost]
  exact Nat.le_mul_of_pos_left _ (by unfold TabSelect.tickPrice; omega)

theorem paid : FlagImage.Local P a z (clock (cursor a) a.pc m t.n xs.length (D.width xs)) :=
  ⟨⟨24+j,e.ticks_le,e.path.path⟩,e.time,e.path.live⟩

theorem growth (r : ForestLoop.Ready t old step 0 xs a) :
    z.mem 113 = a.mem 113 + (capacity xs.length t.n : ℤ) ∧
    z.mem 113 = z.mem 218 + ((xs.length*t.n : ℕ) : ℤ) := by
  constructor
  · rw [r.header.free, e.result.free, Nat.cast_add]
  · rw [e.result.ptr, e.result.free, ← TabAllocate.top_eq, TabAllocate.top, Nat.cast_add]

end Execution

#print axioms caller
#print axioms program
#print axioms clock
#print axioms clock_eq
#print axioms placed
#print axioms Execution.runs
#print axioms Execution.paid
end CVPRelease.AuxFinish
