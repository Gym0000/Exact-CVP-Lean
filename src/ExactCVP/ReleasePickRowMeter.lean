import ExactCVP.ReleasePickRowCopy

/-! Axiom-free formulas for the reference trace. The cumulative function
is a specification of the resident words. The RAM reads them by address. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {N T r : ℕ}

def inclusive (A : Fin N → ℕ) (i : Fin N) :=
  Weights.Pure.total (fun j : Fin (i.val+1) => A (j.castLE i.isLt))

theorem inclusive_eq (A : Fin N → ℕ) : inclusive A = Weights.cumulative A := by
  funext i
  rw [← Lookup.mass_through, inclusive, Weights.Pure.total_eq, ← Lookup.sum_eq, Prefix.mass]
  have e : List.ofFn (fun j : Fin (i.val+1) => A (j.castLE i.isLt)) =
      (List.ofFn A).take (i.val+1) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, Nat.min_eq_left i.isLt]
    · intro j hj hj'
      rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
      rfl
  rw [e]

def searchCost (sums : Fin N → ℕ) : Option (Fin T) → ℕ
  | none => 0
  | some t => 2 + Ticket.ticks sums t.val

def searchLog (base : ℕ) (sums : Fin N → ℕ) : Option (Fin T) → Ticket.Reads
  | none => []
  | some t => Ticket.loadLog base sums (Ticket.visits sums t.val)

open Weights.Pure (firstAccepted total)

def pickerTicks (A : Fin N → ℕ) (x : Weights.FlatTape (total A) r) :=
  let c := Nat.clog 2 (total A)
  let y := Weights.blocks x
  15 + 7*c + (3 + PickTicket.used (total A) y * (9*c+16) +
    searchCost (inclusive A) (firstAccepted (total A) y))

def pickerReads (base src : ℕ) (A : Fin N → ℕ) (x : Weights.FlatTape (total A) r) :=
  let y := Weights.blocks x
  (base+(N-1), (total A : ℤ)) :: (PickTicket.stream (total A) src y ++
    searchLog base (inclusive A) (firstAccepted (total A) y))

theorem pickerTicks_eq (A : Fin N → ℕ) (x : Weights.FlatTape (total A) r) :
    pickerTicks A x = PickTicket.ticks A x := by
  have eq : searchCost (inclusive A) (T := total A) = PickTicket.extraTicks A := by
    rw [inclusive_eq]
    funext t
    cases t <;> rfl
  simp only [pickerTicks,eq,PickTicket.ticks,PickTicket.loopTicks]

theorem pickerReads_eq (base src : ℕ) (A : Fin N → ℕ) (x : Weights.FlatTape (total A) r) :
    pickerReads base src A x = PickTicket.reads base src A x := by
  have eq : searchLog base (inclusive A) (T := total A) = PickTicket.searchReads base A := by
    rw [inclusive_eq]
    funext t
    cases t <;> rfl
  simp only [pickerReads,eq,PickTicket.reads,PickTicket.loopReads]


end CVPRelease.PickRow
