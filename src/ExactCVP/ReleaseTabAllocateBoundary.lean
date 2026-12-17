import ExactCVP.ReleaseTabAllocateStage

/-! Boundary executions with arbitrary old scratch words, clocks and code
placement. Zero count and zero stride have different allocation behavior. -/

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

variable {P : Program} {a : State}

/-- Empty input still runs the complete returning text. No high cell
is ever written and the announced output capacity is zero. -/
theorem empty_placed (h : Below D m l 0) (input : Input D c X y [] a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    ∃ z j, Execution P D c X y A t qSq [] a z j ∧
      z.mem 113 = a.mem 113 ∧ z.mem 218 = a.mem 113 ∧ z.mem 41 = 0 ∧
      z.mem 215 = 0 ∧ z.mem 220 = 0 ∧ z.mem 22 = 1 ∧ z.mem 46 = -1 ∧
      TrimRAM.readRows l z.mem = [] ∧
      ∀ i ≤ j, ∀ b ∈ (run P i a).support, ∀ q > 256, b.mem q = a.mem q := by
  obtain ⟨z, j, e⟩ := placed (xs := []) h input rep live code
  have zero : z.mem 41 = 0 := e.value.count
  have power : z.mem 22 = 1 := by simpa using e.value.result.cap
  have diff := e.value.result.returned.1
  refine ⟨z, j, e, ?_, ?_, zero, e.value.result.active, ?_, power, by omega, e.value.read, ?_⟩
  · simp [e.value.free, input.ports.free, top, output, dense]
  · simp [e.value.out, input.ports.free, output, dense]
  · rw [e.value.result.physical.index.ready.low, TrimRAM.minimum,
      dite_eq_right (by change ¬0 < (0 : ℕ); decide)]
  · intro i le b mem q hi
    have fr := e.saved i le b mem
    rcases lt_or_ge q D.free with lo | lo
    · exact fr.before q hi lo
    · exact fr.after q (by simpa [top, output, dense] using lo)

theorem distinct_empty_tuple (x : Coeff 0) (rest : List (Coeff 0)) :
    distinct (x::rest) = [x] := by
  rw [TableRows.distinct_eq]
  induction rest with
  | nil => simp
  | cons y ys ih =>
    have same : y = x := Subsingleton.elim ..
    subst y
    rw [List.dedup_cons_of_mem List.mem_cons_self, ih]

/-- Positive count at rank zero. Even when the list has no physical
payload, the last-occurrence table contains an actual input position. -/
theorem zero_rank_placed {X : IntTable m 0} {A : Basis m 0}
    (x : Coeff 0) (rest : List (Coeff 0))
    (h : Below D m 0 (x::rest).length) (input : Input D c X y (x::rest) a.mem)
    (rep : Represents c X y A t qSq) (nonneg : 0 ≤ margin c.n₀ qSq)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    let u := (x::rest).length
    ∃ z j, Execution P D c X y A t qSq (x::rest) a z j ∧
      z.mem 113 = ((D.free+3*u : ℕ) : ℤ) ∧ z.mem 218 = z.mem 113 ∧
      z.mem 215 = 1 ∧ z.mem 41 = 1 ∧ TrimRAM.readRows 0 z.mem = [x] ∧
      origin D.free u z.mem 0 = (rest.length : ℤ) ∧
      ∀ i ≤ j, ∀ v ∈ (run P i a).support, ∀ q ≥ D.free+3*u, v.mem q = a.mem q := by
  intro u
  have one : answer c A t qSq (x::rest) = [x] := by
    rw [answer, TabSelect.all_kept, distinct_empty_tuple]
    intro r _ b _
    rw [show r = b from Subsingleton.elim ..]
    exact le_add_of_nonneg_right nonneg
  have len : (answer c A t qSq (x::rest)).length = 1 := by rw [one]; rfl
  obtain ⟨z, j, e⟩ := placed h input rep live code
  have pos : 0 < (answer c A t qSq (x::rest)).length := by omega
  obtain ⟨i, id, _, last, _⟩ := e.value.source ⟨0, pos⟩
  have ge : rest.length ≤ i.val :=
    last ⟨rest.length, by simp⟩ (Subsingleton.elim ..)
  have eq : i.val = rest.length := le_antisymm (Nat.le_of_lt_succ i.isLt) ge
  have same : top D.free u 0 = D.free+3*u := by rw [top_eq, capacity]; ring
  refine ⟨z, j, e, ?_, ?_, ?_, ?_, e.value.read.trans one, id.trans (by rw [eq]), ?_⟩
  · rw [e.value.free, same]
  · rw [e.value.free, e.value.out, top, Nat.mul_zero, Nat.add_zero]
  · rw [e.value.result.active, distinct_empty_tuple]; rfl
  · rw [e.value.count, len]; rfl
  · intro k le v mem q hi
    exact (e.saved _ le _ mem).after q (same.le.trans hi)

/-- An empty result from a nonempty input still advances past all u*l
reserved cells. The complete output buffer remains unchanged. -/
theorem negative_placed (h : Below D m l xs.length) (input : Input D c X y xs a.mem)
    (rep : Represents c X y A t qSq) (neg : margin c.n₀ qSq < 0)
    (live : a.halted = false) (code : At P a.pc (program a.pc)) :
    let u := xs.length
    ∃ z j, Execution P D c X y A t qSq xs a z j ∧ z.mem 41 = 0 ∧
      TrimRAM.readRows l z.mem = [] ∧ z.mem 113 = z.mem 218 + ((u*l : ℕ) : ℤ) ∧
      ∀ i ≤ j, ∀ b ∈ (run P i a).support, ∀ q < u*l,
        b.mem (output D.free u l+q) = a.mem (output D.free u l+q) := by
  have none : answer c A t qSq xs = [] := by
    rw [answer, ← TabSelect.trim_distinct, CleanList.trim_negative _ _ neg]
  obtain ⟨z, j, e⟩ := placed h input rep live code
  refine ⟨z, j, e, by rw [e.value.count, none]; rfl, e.value.read.trans none, ?_, ?_⟩
  · rw [e.value.free, e.value.out, top, Nat.cast_add]
  · intro i le b mem q lt
    exact (e.saved _ le _ mem).outputTail q (by simp [none]) lt

#print axioms empty_placed
#print axioms distinct_empty_tuple
#print axioms zero_rank_placed
#print axioms negative_placed

end CVPRelease.TabAllocate
