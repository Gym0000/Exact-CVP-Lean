import ExactCVP.ReleaseMoveCountRun

/-! # Arbitrary placement, return, and bounds on each actual write -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (WriteBound dest charge tempBits operandBits)
open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open DenomRAM (addrLen addrLen_eq)

variable {P : Program} {x z v : State} {s u : Memory}
  {m n p j : ℕ} {A : Basis m n} {c : Schedule} {log : Log}

/-- The same accounting window is used in every caller. -/
def account (A : Basis m n) (c : Schedule) (p : ℕ) :=
  window m n (Spec.svpBits A).length c.q.size p

structure Certificate (A : Basis m n) (c : Schedule) (p : ℕ) (s u : Memory) (log : Log) : Prop where
  high : 257 < p
  input : Input A c p s
  path : ExactRun (account A c p) text s u log.length writes
  duration : log.length ≤ ticks m n (Spec.svpBits A).length
  result : Result A c p u
  trace : Observed text s log
  order : log.filterMap id = schedule A p

theorem certificate (high : 257 < p) (input : Input A c p s) :
    ∃ u log, Certificate A c p s u log := by
  obtain ⟨v, t, path, le, out, obs, order⟩ := traffic high input
  exact ⟨v, t, high, input, path, le, out, obs, order⟩

theorem schedule_fits (A : Basis m n) (c : Schedule) (p : ℕ) :
    ∀ e ∈ schedule A p, GridRAM.transferFits (account A c p).width e := by
  have b := budget_basic m n (Spec.svpBits A).length
  have full : uBound m n (Spec.svpBits A).length ≤ (account A c p).width := by
    change _ ≤ wordBudget m n (Spec.svpBits A).length c.q.size
    unfold wordBudget
    omega
  rw [schedule, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons]
  refine ⟨⟨(Setup.size_self m).trans (by omega), (Setup.size_self n).trans (by omega),
    by simp⟩, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have lt := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [GridRAM.readAt, GridRAM.sourceWord_eq lt]
  exact (GridRAM.widest_le.mp (GridRAM.fields_bits A).le _ (List.getElem_mem lt)).trans
    ((entry_le A).trans (by omega))

/-- All guarantees concern the same exit and the same number of ticks. -/
structure Placed (P : Program) (x z : State) (A : Basis m n) (c : Schedule) (p : ℕ)
    (log : Log) : Prop where
  cert : Certificate A c p x.mem z.mem log
  pc : z.pc = x.pc + 155
  live : z.halted = false
  span : ∀ limit, x.pc+155 ≤ limit → Span (account A c p) limit P x z log.length
  frame : WritePrefix P x log.length writes
  accesses : Chunks.Follows P x log
  operands : PrefixBounds P x log.length (dest m n p)
    (operandBits (dest m n p) (account A c p).width)
  temps : WriteBound P x log.length (tempBits (dest m n p) (account A c p).width)

theorem Certificate.placed (h : Certificate A c p x.mem u log)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, z.mem = u ∧ Placed P x z A c p log := by
  obtain ⟨z, hz, pc, running, spans⟩ := h.path.steps x rfl
  have host := spans P live here
  rw [text_size] at pc host
  have trace := h.trace P x rfl live here
  have room : 155 ≤ dest m n p := by have := h.high; unfold dest; omega
  have width : ((account A c p).env (lowered text).size).width =
      operandBits (dest m n p) (account A c p).width := by
    rw [text_size, Window.env, show (account A c p).hi = dest m n p from rfl,
      max_eq_left room, operandBits, addrLen_eq]
  refine ⟨z, hz, hz.symm ▸ h, pc, running live, host,
    h.path.writes P x rfl live here, trace, ?_, ?_⟩
  · rw [← width]
    exact regular.operands h.path.steps live here
  · rw [tempBits, ← width]
    refine regular.write_bound h.path.steps live here trace ?_
    rw [width, h.order]
    intro e he
    have base : (account A c p).width ≤ operandBits (dest m n p) (account A c p).width := by
      unfold operandBits
      omega
    have fit := schedule_fits A c p e he
    cases e <;> exact Nat.le_trans fit base

theorem placed_run (high : 257 < p) (input : Input A c p x.mem)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ log z, Placed P x z A c p log := by
  obtain ⟨u, t, h⟩ := certificate high input
  obtain ⟨y, _, out⟩ := h.placed live here
  exact ⟨t, y, out⟩

namespace Placed
variable (h : Placed P x z A c p log)
include h

theorem law : run P log.length x = PMF.pure z := (h.span _ le_rfl).run

theorem member : z ∈ (run P log.length x).support := by rw [h.law]; simp

theorem resume (fuel : ℕ) : run P (log.length+fuel) x = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

theorem time : z.time ≤ x.time + charge (dest m n p) (x.pc+155) (account A c p).width
    (ticks m n (Spec.svpBits A).length) := by
  rw [← show (account A c p).hi = dest m n p from rfl, ← GridRAM.charge_eq]
  exact (h.span _ le_rfl).time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.cert.duration) _)

/-- No prefix, including control transfers, changes either input register,
any basis field, or any of the caller's sixteen reserved registers. -/
theorem prefix_at (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    v.halted = false ∧ SameOutside writes x.mem v.mem ∧ Input A c p v.mem ∧
      (∀ a, 240 ≤ a → a ≤ 255 → v.mem a = x.mem a) ∧
      ∀ a, v.mem a = x.mem a ∨ bits (v.mem a) ≤ tempBits (dest m n p) (account A c p).width := by
  have f := h.frame.frame j le v hv
  exact ⟨GridRAM.live_prefix h.law h.live le hv, f, h.cert.input.keep h.cert.high f,
    preserve f, h.temps.changed le hv⟩

end Placed

#print axioms certificate
#print axioms Certificate.placed
#print axioms placed_run
#print axioms Placed.resume
#print axioms Placed.time
#print axioms Placed.prefix_at

end CVPRelease.MoveCount
