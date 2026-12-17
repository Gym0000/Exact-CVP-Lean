import ExactCVP.ReleaseRoundScore

/-! # Empty-cache initialization and the nonempty transport return -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State WellFormed)
open Spec (Coeff)
open FlagImage (Local)
open RSA.RAM.Lib.Compose (mem_rg)
open TurnWinner (Invariant)
variable {m n : ℕ}

structure Start (r : Core m n) (pc : ℕ) (s : State) : Prop where
  base : Base r
  here : s.pc = pc
  live : s.halted = false
  well : WellFormed s
  tail : ∃ d, Tail r r.script d s.mem
  free : s.mem 212 = (r.floor:ℤ)
  clean : Guest.Clean r.floor s.mem
  room : r.floor + r.charge r.script ≤ r.top

def End (r : Core m n) (b : Branches) (pc : ℕ) :=
  SearchFork.reached (donePC b pc) r.inputLength r.top.size r.change

def finishFee (r : Core m n) (b : Branches) (pc : ℕ) :=
  inspect r b pc + TurnWinner.finishFee r.top.size

variable {r : Core m n} {b : Branches} {s : State} {P : Program}
    {pc : ℕ} {x : Option (Coeff n)}

theorem not_nil (r : Core m n) : r.script ≠ [] := by
  have len : r.script.length = TurnTable.count r.refs.xs.length r.refs.ys.length r.refs.N :=
    TurnTable.requests_length ..
  intro eq
  rw [eq,List.length_nil,TurnTable.count] at len
  omega

theorem boot (h : Start r pc s) (site : Sites P b pc) :
    ∃ z, Local P s z 27 ∧ Ready r pc r.script none z := by
  obtain ⟨z,paid,run,_,ready⟩ := TurnWinner.prologue h.live
    (P:=P) (by rw [h.here]; exact site.init)
  obtain ⟨d,old⟩ := h.tail
  have fr := ready.1
  have keep : Old r.floor s.mem z.mem := by
    constructor
    · intro i hi
      unfold fixed at hi
      exact fr _ (by rw [TurnWinner.initWrites,mem_rg];omega)
    · intro i lo _
      exact fr _ (by rw [TurnWinner.initWrites,mem_rg];omega)
    · exact fr _ (by decide)
  have table := old.restore h.base keep (fr 150 (by decide)) (fr 151 (by decide))
  refine ⟨z,run,d,r.floor,table,?_,run.live,run.well h.well,
    (fr 212 (by decide)).trans h.free,?_,le_rfl,h.room,ready.empty,fun eq => (not_nil r eq).elim⟩
  · rw [paid.next,h.here];rfl
  · intro i hi
    have := h.base.floor.trans hi
    exact (fr _ (by rw [TurnWinner.initWrites,mem_rg];omega)).trans (h.clean _ hi)

theorem close (base : Base r) (site : Sites P b pc) (h : Ready r pc [] x s) :
    ∃ z, Local P s z (finishFee r b pc) ∧ End r b pc (x.getD 0) z := by
  obtain ⟨d,F,h⟩ := h
  obtain ⟨u,out,call⟩ := run base h site
  have loc : u.pc = send b pc := out.path.pc
  have fr := out.preserved
  have keep := h.old.trans (retain out r.floor) le_rfl
  have next := base.transport keep h.low
  have prior := h.incumbent.keep (u:=u.mem) le_rfl le_rfl
    (fun i lo _ => fr.high i (by omega)) (fr.middle _ (by decide) (by decide))
    (fr.middle _ (by decide) (by decide)) (fr.middle _ (by decide) (by decide))
  have free : u.mem 212 = (F:ℤ) := out.out.2.trans h.free
  have width := Nat.size_le_size (Nat.le_of_add_right_le h.room)
  cases x with
  | none => exact (h.nonempty rfl rfl).elim
  | some y =>
    obtain ⟨z,mv,atEnd,_,_,_,answer⟩ := TurnWinner.finish prior free next width
      (call.well h.well) call.live (by rw [loc];exact site.finish)
    exact ⟨z,call.join mv,atEnd.trans (congrArg (· + 2) loc),answer⟩

#print axioms not_nil
#print axioms boot
#print axioms close
end CVPRelease.RoundImage
