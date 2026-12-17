import ExactCVP.ReleaseCanonRowsFrame

/-! # Arbitrary relocation and polynomial bit time -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm (space run_add run_one)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {x q y' : State} {i : ℕ}

/-- Includes the deliberately reserved zero vector. -/
def extra (m n : ℕ) := 2+3*(m*n+m)+m

theorem next_eq (f m n : ℕ) : nextFree f m n = f+extra m n := by
  rw [nextFree, zeros_eq, score_eq, extra]
  omega

def charge (f m n w pc : ℕ) :=
  GridRAM.charge (nextFree f m n+n) (pc+76) (width m n w) (ticks m n)

def addrPoly (m n F P : ℕ) := F+P+extra m n+n+78
def timePoly (m n w F P : ℕ) :=
  let b := addrPoly m n F P
  let q := width m n w+b+3
  (1 + 3*b + q*q) * (38*(m*n+m)+58)

theorem addr_bound (f m n pc : ℕ) :
    addressBits (max (nextFree f m n+n) (pc+76)) ≤ addrPoly m n f.size pc.size := by
  rw [next_eq, Nat.add_assoc, addrPoly]
  have := BatchSetup.size_add f (extra m n+n)
  have := BatchSetup.size_add pc 76
  change Nat.size (max _ _) ≤ _
  rw [max_def]
  split <;> omega

theorem charge_eq (f m n w pc : ℕ) :
    charge f m n w pc = (window f m n w).unit (pc+76) * ticks m n :=
  (GridRAM.charge_eq (window f m n w) _ _).symm

theorem charge_bound (f m n w pc : ℕ) :
    charge f m n w pc ≤ timePoly m n w f.size pc.size := by
  have addr := addr_bound f m n pc
  simp only [charge, GridRAM.charge, DenomRAM.addrLen_eq, rate, timePoly]
  gcongr

theorem polynomial (m n w F P : ℕ) :
    let b := F+P+(2+3*(m*n+m)+m)+n+78
    let q := (m*n+m)*w+(1+m*(2+n*w)+n)+1+b+3
    timePoly m n w F P = (1+3*b+q*q)*(38*(m*n+m)+58) := rfl

/-- A single actual live return. The trace uses this very return memory,
and the bill charges the host instructions with their relocated addresses. -/
structure Execution (P : Program) (x y' : State) (f w : ℕ)
    (A : Basis m n) (t : Fin m → ℚ) : Prop where
  high : 257 < f
  alive : x.halted = false
  site : At P x.pc (program x.pc)
  trace : ∃ b r j, Trace f w A t x.mem b r j y'.mem
  physical : GramRAM.Placed (window f m n w) P x y' text (ticks m n) (writes f m n)
    (Result f w A t x.mem)
  bill : DenomRAM.Billed P x y' (ticks m n)

theorem uniform (h : Entry p d f w A t s) :
    ∃ z, Runs (window f m n w) text s (ticks m n) (writes f m n)
        (fun v => v = z ∧ Result f w A t s v) ∧
      PrefixIn text s (ticks m n) (writes f m n) ∧ SameOutside (writes f m n \ saved) s z ∧
      ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (program x.pc) →
        ∃ y', y'.mem = z ∧ Execution P x y' f w A t := by
  obtain ⟨b, r, j, z, tr⟩ := trace h
  have out := tr.result h
  refine ⟨z, tr.path.runs ⟨rfl,out⟩, tr.path.writes, out.restored, ?_⟩
  rintro P x rfl live here
  obtain ⟨v, mem, counter, alive, span⟩ := tr.path.steps x rfl
  subst z
  have host : GramRAM.Placed (window f m n w) P x v text (ticks m n) (writes f m n)
      (Result f w A t x.mem) :=
    ⟨counter, alive live, out, tr.path.frame, tr.path.writes P x rfl live here, span P live here⟩
  exact ⟨v, rfl, h.highFree, live, here, ⟨b,r,j,tr⟩, host,
    QueryRAM.billed tr.path deterministic live here host.run_eq host.live⟩

theorem placed (h : Entry p d f w A t x.mem)
    (live : x.halted = false) (here : At P x.pc (program x.pc)) :
    ∃ y', Execution P x y' f w A t := by
  obtain ⟨_,_,_,_,go⟩ := uniform h
  obtain ⟨v,_,ex⟩ := go P x rfl live here
  exact ⟨v,ex⟩

namespace Execution
variable (h : Execution P x y' f w A t)
include h

theorem path : ExactRun (window f m n w) text x.mem y'.mem (ticks m n) (writes f m n) := by
  obtain ⟨_,_,_,tr⟩ := h.trace
  exact tr.path

theorem result : Result f w A t x.mem y'.mem := h.physical.result

theorem library : Runs (window f m n w) text x.mem (ticks m n) (writes f m n)
    (fun z => z = y'.mem ∧ Result f w A t x.mem z) := h.path.runs ⟨rfl, h.result⟩

theorem law : run P (ticks m n) x = PMF.pure y' := h.physical.run_eq
theorem live : y'.halted = false := h.physical.live
theorem pc : y'.pc = x.pc + 76 := h.physical.pc

theorem resume (fuel : ℕ) : run P (ticks m n+fuel) x = run P fuel y' := by
  rw [run_add, h.law, PMF.pure_bind]

theorem inside (hi : i < ticks m n) (hq : q ∈ (run P i x).support) :
    x.pc ≤ q.pc ∧ q.pc < x.pc+76 :=
  Decode.confined h.path.steps h.alive h.site hi hq

theorem bounds : PrefixBounds P x (ticks m n) (nextFree f m n+n)
    ((window f m n w).env (x.pc+76)).width := (h.physical.span _ le_rfl).prefix

theorem time : y'.time ≤ x.time + charge f m n w x.pc := by
  rw [charge_eq]
  exact h.physical.time_bound le_rfl

theorem polynomial : y'.time ≤ x.time + timePoly m n w f.size x.pc.size :=
  h.time.trans (Nat.add_le_add_left (charge_bound ..) _)

theorem prefix_at (hi : i ≤ ticks m n) (hq : q ∈ (run P i x).support) :
    q.halted = false ∧ Frame f m n x.mem q.mem ∧
    q.time ≤ x.time + timePoly m n w f.size x.pc.size ∧
    ∀ a, q.mem a = x.mem a ∨ bits (q.mem a) ≤ timePoly m n w f.size x.pc.size := by
  have bound := QueryRAM.prefix_word h.law h.polynomial hi hq
  exact ⟨h.physical.live_at hi hq, frame_of h.high (h.physical.frame_at hi hq),
    (bound 0).1, fun a => (bound a).2⟩

end Execution

#print axioms ticks
#print axioms charge
#print axioms timePoly
#print axioms charge_bound
#print axioms uniform
#print axioms placed
#print axioms Execution.library
#print axioms Execution.prefix_at
#print axioms Execution.polynomial

end CVPRelease.CanonRows
