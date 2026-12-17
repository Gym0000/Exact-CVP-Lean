import ExactCVP.ReleasePickTicketText

/-! # An exact, load-free path through the binary size counter -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

variable {m : Memory} {w : Window} {x a j : ℕ}

private theorem halve_path (room : 256 < w.hi) (large : 2 ≤ (w.env 0).width)
    (hx : x.size ≤ (w.env 0).width) (ha : a.size ≤ (w.env 0).width)
    (vx : m 20 = (x : ℤ)) (va : m 21 = (a : ℤ)) :
    ∃ u, Ticket.Path w Setup.loopWrites (block Setup.halveOps) m u 4 [] ∧
      u 20 = ((x / 2 : ℕ) : ℤ) ∧ u 21 = ((a + 1 : ℕ) : ℤ) := by
  have one : bits (1 : ℤ) ≤ (w.env 0).width := (show bits (1 : ℤ) ≤ 2 by decide).trans large
  have two : bits (2 : ℤ) ≤ (w.env 0).width := large
  have safe : safeBlock w Setup.halveOps m := by
    simp [Setup.halveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, vx, va, addressBits,
      FasterSVP.RAM.bitsN, one, two]
    omega
  have wr : writesIn Setup.loopWrites Setup.halveOps m := by
    simp [Setup.halveOps, writesIn, Named.Op.lower, Op.writeAddress, Setup.loopWrites]
  refine ⟨_, Ticket.Path.block Setup.halveOps safe wr, ?_⟩
  simp [Setup.halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, vx, va]

private theorem counter_path (room : 256 < w.hi) (large : 2 ≤ (w.env 0).width)
    (vx : m 20 = (x : ℤ)) (va : m 21 = (a : ℤ))
    (len : x.size = j) (fit : a+j ≤ (w.env 0).width) :
    ∃ u, Ticket.Path w Setup.loopWrites (.whilePos r[20] (block Setup.halveOps)) m u
      (7*j+3) [] ∧ u 21 = ((a+j : ℕ) : ℤ) := by
  induction j generalizing m x a with
  | zero =>
    have zero : x = 0 := by
      by_contra h
      have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
      omega
    have off : ¬0 < m 20 := by simp [vx, zero]
    have wide : bits (m 20) ≤ (w.env 0).width := by rw [vx, Setup.bits_nat, len]; omega
    refine ⟨_, Ticket.Path.finish (r := r[20]) off room (by decide) wide, ?_⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, va]
  | succ j ih =>
    have pos : 0 < x := Nat.size_pos.mp (by omega)
    have on : 0 < m 20 := by rw [vx]; omega
    have wide : bits (m 20) ≤ (w.env 0).width := by rw [vx, Setup.bits_nat, len]; omega
    obtain ⟨v, step, v20, v21⟩ := halve_path room large (by omega : x.size ≤ (w.env 0).width)
      ((Setup.size_self a).trans (by omega)) vx va
    have len' := Setup.size_half pos
    obtain ⟨u, rest, res⟩ := ih (m := v.update ctl 1) (x := x/2) (a := a+1)
      (by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using v20)
      (by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using v21)
      (by omega) (by omega)
    rw [show 7*(j+1)+3 = 1+4+2+(7*j+3) by omega, show a+(j+1) = a+1+j by omega]
    exact ⟨u, Ticket.Path.more (r := r[20]) on room (by decide) wide step rest, res⟩

/-- A trace refinement of the counter bound, with the exit transfer included. -/
theorem size_path (room : 256 < w.hi) (wide : x.size ≤ (w.env 0).width)
    (vx : m 20 = (x : ℤ)) :
    ∃ u, Ticket.Path w Setup.loopWrites Setup.sizeText m u (1+(7*x.size+3)) [] ∧
      u 21 = (x.size : ℤ) := by
  have large : 2 ≤ (w.env 0).width := by simp only [Window.env]; omega
  have start := Lookup.Pass.atom (Build.const_run (w := w) (E := Setup.loopWrites) (m := m)
    r[21] 0 room (by decide) (Nat.zero_le _))
  obtain ⟨u, rest, res⟩ := counter_path (m := m.update 21 0) (x := x) (a := 0) room large
    (by simp [Finsupp.update_apply, vx]) (by simp) rfl (by simpa using wide)
  exact ⟨u, start.seq rest, by simpa using res⟩

#print axioms size_path

end CVPRelease.PickTicket
