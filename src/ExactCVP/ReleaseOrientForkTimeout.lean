import ExactCVP.ReleaseOrientForkCall

/-! # A fully instantiated dense slot on compulsory double timeout

If the two input counts alone exceed the meter limit, no draw can
be accepted in either order. This example has a real dense entry,
two indirect stores to potentially dirty flags and a real fold return.
It exercises the slot interface without postulating a dense solver.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

namespace Timeout

/-- Lower bound on every draw's charge, regardless of its fibers. -/
theorem reject (c : Schedule) (B : Basis m n) (t a b : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (big : Meter.limit c n < xs.length + ys.length)
    (Z : Program) (T : ℕ → ℕ) :
    DenseCoeff.law c B t a b h xs ys Z T = PMF.pure none := by
  have all {j : ℕ} (φ : CVP.Recombination.Draw j n) :
      DenseCoeff.onDrawWith c B t a b h xs ys (DenseCoeff.interpret n Z T) φ = PMF.pure none :=
    DenseCoeff.onDrawWith_timeout _ _ _ _ _ _ _ _ _ _ (by simp only [DenseCoeff.charge]; omega)
  unfold DenseCoeff.law DenseCoeff.runWith
  simp only [bind, PMF.bind_const, all]

theorem orders (big : Meter.limit r.c n < r.u+r.v) (Z : Program) (T : ℕ → ℕ) :
    r.orders Z T = PMF.pure (none, none) := by
  rw [Request.orders, reject _ _ _ _ _ _ _ _ big, PMF.pure_bind,
    reject _ _ _ _ _ _ _ _ (show Meter.limit r.c n < r.v+r.u by omega), PMF.pure_map]

def ops : Ops :=
  [.const r[209] 0, .add r[222] r[129] r[209], .const r[224] 2,
   .add r[223] r[222] r[224], .add r[225] r[223] r[224],
   .store r[222] r[209], .store r[223] r[209]]

def slot : Text := block ops
def area (F : ℕ) : Window := ⟨258, F+4, 0, by decide⟩
def cells (F : ℕ) := low ∪ {F, F+2}
def reply (r : Request m n) : Packet n := ⟨none, none, r.F, r.F+4⟩

def budget (r : Request m n) (pc : ℕ) : Caps :=
  ⟨(area r.F).unit (foldPC slot pc) * 7, 0, r.F+4⟩

theorem size : (lowered slot).size = 7 := rfl
theorem clean : coinFree (lowered slot) = true := rfl

theorem frame {u v : Memory} (hi : 258 ≤ r.F) (fr : SameOutside (cells r.F) u v) :
    Keep r.F u v := by
  constructor <;> intro j a b <;> apply fr <;>
    simp only [cells, Finset.mem_union, mem_low, Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem slot_exact {u : Memory} (a : Raw r u) (tail : Guest.Clean (r.F+4) u) :
    ∃ v, ExactRun (area r.F) slot u v 7 (cells r.F) ∧ Delivered r 0 (reply r) v := by
  have hi := a.layout.high
  have two : bits (2 : ℤ) ≤ ((area r.F).env 0).width :=
    address_word (i := 2) (by change 2 ≤ r.F+4; omega)
  have base : addressBits r.F ≤ ((area r.F).env 0).width :=
    address_word (i := r.F) (Nat.le_add_right ..)
  have next : bits ((r.F : ℤ)+2) ≤ ((area r.F).env 0).width := by
    rw [show (r.F : ℤ)+2 = ((r.F+2 : ℕ) : ℤ) by omega]
    exact address_word (by change r.F+2 ≤ r.F+4; omega)
  have addr : ((r.F : ℤ)+2).toNat = r.F+2 := by omega
  have safe : safeBlock (area r.F) ops u := by
    simp [ops, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      Op.instruction, Op.eval, Finsupp.update_apply, memoryAddresses, operands, a.regs.free,
      show 209 ≠ r.F by omega, show 223 ≠ r.F by omega, two, base, next, addr]
    simp only [area]
    omega
  have wr : writesIn (cells r.F) ops u := by
    simp [ops, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, Op.eval,
      cells, mem_low, Finsupp.update_apply, a.regs.free, show 223 ≠ r.F by omega, addr]
  have path := ExactRun.ofBlock ops safe wr
  have after : Guest.Clean (r.F+4) (evalBlock ops u) := by
    intro i le
    apply Eq.trans _ (tail i le)
    apply path.frame
    simp only [cells, Finset.mem_union, mem_low, Finset.mem_insert, Finset.mem_singleton]
    omega
  have regs : evalBlock ops u 222 = (r.F : ℤ) ∧
      evalBlock ops u 225 = ((r.F+4 : ℕ) : ℤ) ∧
      evalBlock ops u r.F = 0 ∧ evalBlock ops u (r.F+2) = 0 := by
    simp [ops, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval,
      Finsupp.update_apply, a.regs.free, addr, show 223 ≠ r.F by omega,
      show 209 ≠ r.F by omega, show 222 ≠ r.F by omega, show 225 ≠ r.F by omega,
      show 222 ≠ r.F+2 by omega, show 225 ≠ r.F+2 by omega]
    omega
  exact ⟨_, path, Nat.le_add_right .., regs.1, regs.2.1, after, hi,
    show r.F+4 ≤ r.F+4+n from Nat.le_add_right ..,
    ⟨regs.2.2.1, fun _ e => nomatch e⟩, ⟨regs.2.2.2, fun _ e => nomatch e⟩, trivial⟩

theorem slot_runs {u : Memory} (a : Raw r u) (tail : Guest.Clean (r.F+4) u) :
    Runs (area r.F) slot u 7 (cells r.F) (Delivered r 0 (reply r)) ∧
    PrefixIn slot u 7 (cells r.F) := by
  obtain ⟨_, path, out⟩ := slot_exact a tail
  exact ⟨path.runs out, path.writes⟩

theorem actual (big : Meter.limit r.c n < r.u+r.v) (entry : DenseEntry r slot P pc z)
    (tail : Guest.Clean (r.F+4) z.mem) (Z : Program) (T : ℕ → ℕ) :
    ∃ y, Paid (area r.F) (foldPC slot pc) P z y 7 (cells r.F) ∧
      Delivered r 0 (reply r) y.mem ∧
      DenseRun r slot (budget r pc) Z T P pc z (PMF.pure ⟨(none,none), y, 7⟩) := by
  obtain ⟨_, path, out⟩ := slot_exact entry.raw tail
  have eq : z.pc + (lowered slot).size = foldPC slot pc := by rw [entry.site]; rfl
  obtain ⟨y, paid, pos, res⟩ :=
    pay (post := Delivered r 0 (reply r)) path out entry.live entry.placed eq.le
  refine ⟨y, paid, res, ⟨?_, ?_, ?_⟩, ?_⟩
  · have seg := (Flow.at_entry P y ((none,none) : Replies n)).prepend paid.span.run
    rw [PMF.pure_map, Nat.add_zero] at seg
    exact seg.weaken (paid.ticks le_rfl)
  · rw [orders big, PMF.pure_map]
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    exact ⟨⟨paid.live, pos.trans eq, reply r, rfl, le_rfl, res⟩, paid.span.time⟩
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    change Framed P r.F z y 7
    exact ⟨by rw [paid.span.run, PMF.mem_support_pure_iff],
      fun i hi u hu _ => frame entry.raw.layout.high (paid.written.frame i hi u hu)⟩

theorem supplies (big : Meter.limit r.c n < r.u+r.v) (Z : Program) (T : ℕ → ℕ)
    (P : Program) (pc : ℕ) : Supplies r slot (budget r pc) Z T P pc := by
  intro z entry tail
  obtain ⟨_, _, _, ok⟩ := actual big entry
    (fun _ le => tail _ ((Nat.le_add_right ..).trans le)) Z T
  exact ⟨_, ok⟩

#print axioms slot
#print axioms orders
#print axioms slot_runs
#print axioms actual
#print axioms supplies
end Timeout

end CVPRelease.OrientFork

