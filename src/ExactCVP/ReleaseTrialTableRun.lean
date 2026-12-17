import ExactCVP.ReleaseTrialTableImage

/-! # One placed execution from the two filter results -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Memory Program State run space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (Schedule)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open GridSwitch (upperBase next)
open TurnTable (writes window trace)
open FlagImage (Local)

variable {m n X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {P : Program} {s z : State}

def text : Text := TurnTable.text
def program (pc : ℕ) : Program := TurnTable.code pc

theorem program_length (pc : ℕ) : (program pc).length = 57 := TurnTable.code_length pc

/-- The same exit supplies the memory certificate and the run of the host. -/
structure Execution (B : Basis m n) (c : Schedule) (us : List (Coeff n))
    (X : ℕ) (P : Program) (s z : State) : Prop where
  arrays : Arrays B c X s.mem
  rows : Rows B c us X s.mem
  free : s.mem 212 = (next B c X:ℤ)
  live : s.halted = false
  here : Guest.Placed P s.pc (program s.pc)
  placed : TurnTable.Placed P s z X (coldPairs B c).length (upperBase B c X)
    (hotPairs B c).length (copies c n) (next B c X)
  image : Image B c X z.mem
  retained : Rows B c us X z.mem

/-- No cleanliness condition on the destination. -/
theorem place (arrays : Arrays B c X s.mem) (rows : Rows B c us X s.mem)
    (free : s.mem 212 = (next B c X:ℤ)) (live : s.halted = false)
    (here : Guest.Placed P s.pc (program s.pc)) :
    ∃ z, Execution B c us X P s z := by
  obtain ⟨l,r⟩ := arrays.resident
  obtain ⟨z,p,_,xs,ys,_⟩ := TurnTable.placed_arrays (x := s) (P := P)
    arrays.frontier arrays.args free l r live here
  have keep := TurnTable.preserved arrays.frontier p.path.frame
  exact ⟨z,arrays,rows,free,live,here,p,⟨⟨arrays.high,p.out.args,xs,ys⟩,p.out⟩,
    rows.keep (GridSwitch.nextBound B c X).1 keep⟩

namespace Execution
variable (e : Execution B c us X P s z)
include e

theorem certificate :
    let W := window X (coldPairs B c).length (upperBase B c X)
      (hotPairs B c).length (copies c n) (next B c X)
    let E := writes (next B c X) (total B c)
    let K := duration B c
    Runs W text s.mem K E (fun v => v = z.mem ∧ Image B c X v ∧ Rows B c us X v) ∧
    Steps W text s.mem z.mem K ∧ PrefixIn text s.mem K E ∧ SameOutside E s.mem z.mem ∧
    WritePrefix P s K E ∧ run P K s = PMF.pure z ∧ z.pc = s.pc+57 ∧ z.halted = false ∧
    z.time ≤ s.time + charge B c X s.pc ∧ ∀ fuel, run P (K+fuel) s = run P fuel z := by
  have p := e.placed
  exact ⟨p.path.runs ⟨rfl,e.image,e.retained⟩,p.path.steps,p.path.writes,p.path.frame,p.frame,
    p.law,p.pc,p.live,p.time,p.resume⟩

/-- Even at an intermediate instruction, neither input grid nor any
movement row has been invalidated. -/
theorem prefix_at {j : ℕ} {y : State} (hj : j ≤ duration B c) (hy : y ∈ (run P j s).support) :
    y.halted = false ∧ SameOutside (writes (next B c X) (total B c)) s.mem y.mem ∧
    TurnTable.Preserved (next B c X) (total B c) s.mem y.mem ∧
    Arrays B c X y.mem ∧ Rows B c us X y.mem ∧ y.time ≤ s.time + charge B c X s.pc := by
  obtain ⟨live,fr,keep,paid⟩ := e.placed.prefix_at e.arrays.frontier hj hy
  exact ⟨live,fr,keep,e.arrays.keep fr,e.rows.keep (GridSwitch.nextBound B c X).1 keep,paid⟩

/-- Each indirect access is a forward store of one word of the encoding. -/
theorem traffic :
    let log := trace X (coldPairs B c).length (upperBase B c X)
      (hotPairs B c).length (copies c n) (next B c X)
    log.length = duration B c ∧ Chunks.Follows P s log ∧
    log.filterMap id = GridRAM.stores (next B c X) (TurnTable.encode (TurnTable.read z.mem)) ∧
    GridRAM.WriteBound P s (duration B c) (TurnTable.wordBudget (bits B c X)) ∧
    z.peak ≤ max s.peak (space s.mem + TurnTable.extraSpace (total B c) (bits B c X)) := by
  have small := TurnTable.writes_bound (P := P) (x := s) e.arrays.frontier e.arrays.args
    e.free e.placed.path e.live e.here
  rw [e.image.out.read_eq]
  exact ⟨TurnTable.trace_length ..,TurnTable.observed e.arrays.frontier e.arrays.args e.free
    P s rfl e.live e.here,TurnTable.trace_stores ..,small,e.placed.peak e.arrays.frontier small⟩

theorem clean (h : Guest.Clean (s.mem 212).toNat s.mem) : Guest.Clean (z.mem 212).toNat z.mem := by
  rw [e.free, Int.toNat_natCast] at h
  rw [e.image.out.next, Int.toNat_natCast]
  have keep := TurnTable.preserved e.arrays.frontier e.placed.path.frame
  exact fun j hj => (keep.later j hj).trans (h _ ((Nat.le_add_right ..).trans hj))

theorem paid {L : ℕ} (limit : total B c ≤ capacity c n L)
    (cap : (next B c X).size ≤ FilterPrice.pointers c n L) :
    Local P s z (price c s.pc n L) ∧ (z.mem 212).toNat.size ≤ pointers c n L := by
  have bound := bits_le B cap
  have cost : charge B c X s.pc ≤ price c s.pc n L := by
    simp only [charge, price, TurnTable.timeBudget]
    gcongr
  have bill := e.placed.time.trans (Nat.add_le_add_left cost _)
  have member : z ∈ (run P (duration B c) s).support := by
    rw [duration,e.placed.law]; simp
  have steps := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks member e.placed.live).trans bill)
  rw [e.image.out.next,Int.toNat_natCast]
  exact ⟨⟨⟨_,steps,e.placed.law⟩,bill,e.placed.live⟩,next_bits B cap⟩

end Execution

/-- Original-input charge, exact fuel, pointer bound and law all refer
to the exit of this single execution. -/
theorem execute (full : LinearIndependent ℚ A.col) (entry : Positions.Ready c A t x us s)
    (here : Guest.Placed P s.pc (program s.pc)) :
    ∃ z, Local P s z (price c s.pc n (cvpBits A t).length) ∧ z.pc = s.pc+57 ∧
      Ready c A t x us z ∧
      Execution (replay A x n).basis c us (s.mem 131).toNat P s z ∧
      ∀ Z T, walk (replay A x n).basis t z.mem c Z T =
        Positions.walk (replay A x n).basis t s.mem c Z T := by
  obtain ⟨X,arrays,rows,free⟩ := source entry
  obtain ⟨z,e⟩ := place arrays rows free entry.live here
  have cap := entry.bound
  rw [free,Int.toNat_natCast] at cap
  obtain ⟨paid,ptr⟩ := e.paid (total_le full t x c) cap
  have r : Ready c A t x us z := by
    refine ⟨⟨s,entry,e.placed.pc,e.image.out.base.trans free.symm,?_,paid.time⟩,?_,?_,
      e.placed.live,paid.well entry.well,e.clean entry.clean,ptr⟩
    · rw [free,e.image.out.length,Int.toNat_natCast,Int.toNat_natCast]
      exact e.placed.path.frame
    · rw [e.image.out.args.coldBase,Int.toNat_natCast]
      exact e.image
    · rw [e.image.out.args.coldBase,Int.toNat_natCast]
      exact e.retained
  rw [arrays.args.coldBase,Int.toNat_natCast]
  exact ⟨z,paid,e.placed.pc,r,e,r.law entry⟩

#print axioms text
#print axioms program
#print axioms program_length
#print axioms place
#print axioms Execution.certificate
#print axioms Execution.prefix_at
#print axioms Execution.traffic
#print axioms Execution.clean
#print axioms Execution.paid
#print axioms execute
end CVPRelease.TrialTable
