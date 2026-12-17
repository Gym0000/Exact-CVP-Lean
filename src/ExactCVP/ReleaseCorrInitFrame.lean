import ExactCVP.ReleaseCorrInitCommit

/-!
# Excluding every earlier high buffer throughout the actual caller

Combine the lower-store invariant with the existing upper write bound.
The argument uses the supplied host and the very same execution as
`Correction.run_caller`. It does not depend on the number of passes.
-/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm (Instr deterministicState)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

namespace Frame

variable {e b N j k : ℕ} {u : Memory} {i : Instr} {q r : Program}

variable {P : Program} {s v z : State}

/-- Recover the actual instruction and its relative verification condition. -/
theorem fetched (place : At P e (Correction.code e)) (lo : e ≤ v.pc) (hi : v.pc < e+120)
    (b N : ℕ) :
    ∃ i : Instr, P[v.pc]? = some i ∧ i ≠ .halt ∧ (∀ a, i ≠ .randBit a) ∧
      Valid e b N (v.pc-e) i := by
  have lt : v.pc-e < (Correction.code e).length := by rw [Correction.code_length]; omega
  have get := place _ lt
  rw [Nat.add_sub_of_le lo, List.getElem?_eq_getElem lt] at get
  have bank := List.all_eq_true.mp (Correction.code_bank e) _ (List.getElem_mem lt)
  refine ⟨_, get, ?_, ?_, by simpa only [Nat.zero_add] using (full e b N).get (List.getElem?_eq_getElem lt)⟩
  · intro eq
    rw [eq] at bank
    contradiction
  · intro a eq
    rw [eq] at bank
    contradiction

theorem reachable (place : At P e (Correction.code e)) (start : s.pc = e)
    (core : Core b N s.mem) (init : Inv b N 0 s.mem)
    (inside : ∀ a < k, ∀ y ∈ (run P a s).support, e ≤ y.pc ∧ y.pc < e+120 ∧ y.halted = false)
    (le : j ≤ k) (hv : v ∈ (run P j s).support) :
    Core b N v.mem ∧ Inv b N (v.pc-e) v.mem := by
  induction j generalizing v with
  | zero =>
    obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    rw [start, Nat.sub_self]
    exact ⟨core, init⟩
  | succ j ih =>
    rw [LinftySVP.Algorithm.run_add, PMF.mem_support_bind_iff] at hv
    obtain ⟨w, hw, last⟩ := hv
    obtain ⟨lo, hi, live⟩ := inside j le w hw
    obtain ⟨op, get, nh, nr, valid⟩ := fetched place lo hi b N
    obtain ⟨base, localInv⟩ := ih (by omega) hw
    obtain ⟨ok, next⟩ := valid w.mem base localInv
    rw [Nat.add_sub_of_le lo] at next
    rw [LinftySVP.Algorithm.run_one,
      LinftySVP.Algorithm.step_deterministic P w op live get nh nr,
      PMF.mem_support_pure_iff] at last
    subst v
    exact ⟨base.next w.pc ok, next⟩

end Frame

/-- The descriptor is read-only throughout the caller. The only high
destinations are scores, fuel, spill, candidates and the point. -/
def callerWrites (b N top : ℕ) :=
  Finset.range 30 ∪ (rg b N ∪ rg (b+N+8) (top-(b+N+8)))

theorem mem_callerWrites {a b N top : ℕ} : a ∈ callerWrites b N top ↔
    a < 30 ∨ (b ≤ a ∧ a < b+N) ∨ (b+N+8 ≤ a ∧ a < top) := by
  simp only [callerWrites, Finset.mem_union, Finset.mem_range, mem_rg]
  omega

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

variable {b cp up cap off : ℕ} {l : CVPBase.Distance.Rows.Layout} {load : Bool}

theorem core_of_ready (h : Correction.Ready B t c us l b cp up u) :
    Frame.Core b (count us) u ∧ Frame.Inv b (count us) 0 u := by
  have reg := h.input.source
  have room := h.room
  have high := h.high
  have coeff : (↑(b+count us+8) : ℤ) ≤ u 22 := by rw [reg.header.coeff]; omega
  refine ⟨⟨h.low, reg.header.table, reg.header.length, ?_, ?_⟩, ?_⟩
  · exact coeff.trans_eq (h.input.descriptor 4 (by decide)).symm
  · have pt : (↑(b+count us+8) : ℤ) ≤ u 24 := by rw [reg.pointAddr]; omega
    exact pt.trans_eq (h.input.descriptor 6 (by decide)).symm
  · simpa [Frame.Inv, Frame.initial] using coeff

theorem resident_writes (place : At P s.pc (Correction.code s.pc))
    (h : Correction.Ready B t c us l b cp up s.mem)
    (body : Correction.Returned P s B t c us l b cp up cap k z) :
    WritePrefix P s k (callerWrites b (count us) (cp+n)) := by
  obtain ⟨core, start⟩ := core_of_ready h
  intro j hj y hy live op get a hit
  have hi := Finset.mem_range.mp (body.writes j hj y hy live op get a hit)
  obtain ⟨lo, lt, _⟩ := body.inside j hj y hy
  obtain ⟨i, f, _, _, valid⟩ := Frame.fetched place lo lt b (count us)
  rw [get, Option.some.injEq] at f
  subst i
  obtain ⟨base, inv⟩ := Frame.reachable place rfl core start body.inside hj.le hy
  have ok := (valid y.mem base inv).1 a hit
  rw [mem_callerWrites]
  unfold Frame.Allowed at ok
  omega

theorem leg_writes (r : Correction.Leg P s load b N cap cp off k z)
    (placed : At P s.pc (Correction.part load off))
    (live : s.halted = false) (lo : 8 ≤ off) (hi : b+N+off < cp) (n : ℕ) :
    WritePrefix P s k (callerWrites b N (cp+n)) := by
  rw [Correction.part_eq load off s.pc] at placed
  refine writePrefix_mono (r.localWrites P s rfl live placed) ?_
  intro a ha
  simp only [Correction.writes, Finset.mem_insert, Finset.mem_singleton] at ha
  rw [mem_callerWrites]
  split at ha <;> omega

/-- This strengthens the public caller's prefix bound without changing
the caller or requiring any new entry registers. -/
theorem caller_writes (place : At P s.pc (Correction.caller s.pc)) (live : s.halted = false)
    (h : Correction.Ready B t c us l b cp up s.mem) (room : b+count us+9 < l.coeff)
    (call : Correction.Called P s B t c us l b cp up cap k z) :
    WritePrefix P s k (callerWrites b (count us) (cp+n)) := by
  obtain ⟨_, a, _, d, _, w, _, rfl, save, refill, body, restore⟩ := call
  have high := h.high
  have pos₁ : At P a.pc (Correction.part false 8) := by
    rw [save.pc]; exact place.left.right.left
  have pos₂ : At P d.pc (Correction.code d.pc) := by
    rw [refill.pc, save.pc]; exact place.left.right.right
  have pos₃ : At P w.pc (Correction.part true 9) := by
    rw [body.pc, refill.pc, save.pc]
    have pos := place.right
    rw [List.length_append, Correction.once_length] at pos
    exact pos
  have ready := refill.ready (save.ready h (by decide) room) le_rfl (by omega)
  rw [Nat.add_assoc, Nat.add_assoc]
  exact writePrefix_append save.span.run
    (leg_writes save place.left.left live (by decide) (by omega) n)
    (writePrefix_append refill.span.run (leg_writes refill pos₁ save.live le_rfl (by omega) n)
      (writePrefix_append body.law (resident_writes pos₂ ready body)
        (leg_writes restore pos₃ body.live (by decide) (by omega) n)))

#print axioms Frame.reachable
#print axioms resident_writes
#print axioms caller_writes

end CVPRelease.CorrInit
