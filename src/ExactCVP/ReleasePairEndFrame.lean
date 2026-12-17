import ExactCVP.ReleasePairEndTransfer

/-!
# Five instructions on each side of the search

Both fragments use the same address bound F+1. The value in 257 is
arbitrary, including negative values. Its width is charged twice, including
the read back from F. Neither fragment reads any old scratch value.
-/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Checked)
open OrderFrame (image)
open FlagImage (Local)

def area (F w : ℕ) : Window := ⟨258, F+1, w, by decide⟩

def frameFee (F w : ℕ) :=
  let a := (F+1).size
  (1 + 3*a + (w+a+3)^2)*5

theorem unit_fee (F w : ℕ) : (area F w).unit 0 * 5 = frameFee F w := by
  simp only [Window.unit, Window.env, area, Nat.max_zero, frameFee]
  rfl

variable {F w i : ℕ} {u v : Memory} {os : Ops} {P : Program} {s z : State}

theorem mem_cells {j : ℕ} : j ∈ cells i ↔ j = 20 ∨ j = 21 ∨ j = 129 ∨ j = i := by
  simp only [cells, Finset.mem_insert, Finset.mem_singleton]

theorem push_checked (hi : 265 ≤ F) (ptr : u 129 = (F : ℤ)) (wide : bits (u 257) ≤ w) :
    ∃ v, Checked (area F w) pushOps u v (cells F) ∧ v F = u 257 ∧
      v 129 = ((F+1 : ℕ) : ℤ) := by
  have a : bits 257 ≤ ((area F w).env 0).width :=
    address_word (i := 257) (by change 257 ≤ F+1; omega)
  have b : addressBits F ≤ ((area F w).env 0).width := address_word (Nat.le_succ F)
  have d : 1 ≤ ((area F w).env 0).width := by simp [Window.env]
  have e : bits (u 257) ≤ ((area F w).env 0).width := data_word wide
  have ne : F ≠ 129 ∧ F ≠ 20 ∧ F ≠ 21 := by omega
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [pushOps, safeBlock, safeOp, lower, instruction, eval, memoryAddresses, operands,
      Finsupp.update_apply, ptr, a, b, d, e, Ne.symm ne.1]
    simp only [area]
    omega
  · simp [pushOps, writesIn, lower, writeAddress, eval, Finsupp.update_apply, ptr, mem_cells]
  · simp [pushOps, evalBlock, lower, eval, Finsupp.update_apply, ptr, ne.1, ne.2.1, Ne.symm ne.1]

theorem pop_checked (hi : 265 ≤ F) (ptr : u 129 = ((F+1 : ℕ) : ℤ)) (wide : bits (u F) ≤ w) :
    ∃ v, Checked (area F w) popOps u v (cells 257) ∧ v 257 = u F ∧ v 129 = (F : ℤ) := by
  have a : bits 257 ≤ ((area F w).env 0).width :=
    address_word (i := 257) (by change 257 ≤ F+1; omega)
  have b : addressBits F ≤ ((area F w).env 0).width := address_word (Nat.le_succ F)
  have c : bits (u 129) ≤ ((area F w).env 0).width := by rw [ptr]; exact address_word le_rfl
  have d : 1 ≤ ((area F w).env 0).width := by simp [Window.env]
  have e : bits (u F) ≤ ((area F w).env 0).width := data_word wide
  have sub : u 129 - 1 = (F : ℤ) := by omega
  have ne : F ≠ 129 ∧ F ≠ 20 := by omega
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [popOps, safeBlock, safeOp, lower, instruction, eval, memoryAddresses, operands,
      Finsupp.update_apply, sub, a, b, c, d, e, ne.1, ne.2]
    simp only [area]
    omega
  · simp [popOps, writesIn, lower, writeAddress, eval, Finsupp.update_apply, mem_cells]
  · simp [popOps, evalBlock, lower, eval, Finsupp.update_apply, sub, ne.1, ne.2]

theorem push_runs (hi : 265 ≤ F) (ptr : u 129 = (F : ℤ)) (wide : bits (u 257) ≤ w) :
    Runs (area F w) push u 5 (cells F) (fun v =>
      v F = u 257 ∧ v 129 = ((F+1 : ℕ) : ℤ) ∧ SameOutside (cells F) u v) ∧
    PrefixIn push u 5 (cells F) := by
  obtain ⟨_, c, saved, free⟩ := push_checked hi ptr wide
  exact ⟨c.exactRun.runs ⟨saved, free, c.frame⟩, c.exactRun.writes⟩

theorem pop_runs (hi : 265 ≤ F) (ptr : u 129 = ((F+1 : ℕ) : ℤ)) (wide : bits (u F) ≤ w) :
    Runs (area F w) pop u 5 (cells 257) (fun v =>
      v 257 = u F ∧ v 129 = (F : ℤ) ∧ SameOutside (cells 257) u v) ∧
    PrefixIn pop u 5 (cells 257) := by
  obtain ⟨_, c, saved, free⟩ := pop_checked hi ptr wide
  exact ⟨c.exactRun.runs ⟨saved, free, c.frame⟩, c.exactRun.writes⟩

/-- A common physical witness for the library span, the exact elapsed
charge, and the write set at each supported prefix. -/
structure Step (P : Program) (os : Ops) (F w i : ℕ) (s z : State) : Prop where
  live : s.halted = false
  site : Guest.Placed P s.pc (image os)
  check : Checked (area F w) os s.mem z.mem (cells i)
  len : os.length = 5
  next : z.pc = s.pc+5
  path : Clear.Path P s z 5 (Clear.blockCharge os s.mem) (cells i)

theorem step (h : Checked (area F w) os s.mem u (cells i)) (len : os.length = 5)
    (live : s.halted = false) (here : Guest.Placed P s.pc (image os)) :
    ∃ z, Step P os F w i s z ∧ z.mem = u := by
  have loc : At P s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [OrderFrame.fixed]
    exact here
  obtain ⟨z, mem, pc, running, spans⟩ := h.exactRun.steps s rfl
  have path := (spans P live loc _ le_rfl).run
  have clock := Clear.block_time h.safe live loc path
  have wr := h.exactRun.writes P s rfl live loc
  rw [OrderFrame.text_size, len] at pc
  rw [len] at path wr
  exact ⟨z, ⟨live, here, mem.symm ▸ h, len, pc, path, running live, clock, wr⟩, mem⟩

theorem Step.control (h : Step P os F w i s z) :
    Runs (area F w) (block os) s.mem 5 (cells i) (fun v => v = z.mem) ∧
    PrefixIn (block os) s.mem 5 (cells i) ∧ WritePrefix P s 5 (cells i) ∧
    SameOutside (cells i) s.mem z.mem ∧
    (∀ k ≤ 5, ∀ y ∈ (run P k s).support, SameOutside (cells i) s.mem y.mem) ∧
    run P 5 s = PMF.pure z ∧ z.time = s.time + Clear.blockCharge os s.mem ∧
    Local P s z (frameFee F w) := by
  have ex := h.check.exactRun
  rw [h.len] at ex
  have bill := WalkAdvance.charge_bound h.check.safe
  rw [h.len, unit_fee] at bill
  have le : 5 ≤ frameFee F w := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨ex.runs rfl, ex.writes, h.path.writes, h.path.frame, h.path.writes.frame,
    h.path.run_eq, h.path.time, ⟨5, le, h.path.run_eq⟩,
    h.path.time.le.trans (Nat.add_le_add_left bill _), h.path.live⟩

theorem Step.paid (h : Step P os F w i s z) : Local P s z (frameFee F w) :=
  h.control.2.2.2.2.2.2.2

#print axioms push_checked
#print axioms pop_checked
#print axioms push_runs
#print axioms pop_runs
#print axioms step
#print axioms Step.control
end CVPRelease.PairEnd
