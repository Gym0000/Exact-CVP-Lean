import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseTurnTable
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTrialTableBoundary

/-!
# Physical trial descriptors between the filtered scans and the consumer

The installed fragment starts at `TrialGate.start S`. Its 57 instructions
advance to `TrialTable.start S`. With the cold and hot lengths a and b,
and N copies from register 125, it runs for 24 + 15a + 20abN ticks.
The old frontier becomes register 150. Register 151 counts a + 1 + abN
records of three words each. Register 212 points just beyond them.

* `place` works in an arbitrary host with unrestricted destination words.
  `Execution.certificate`, `Execution.traffic` and `Execution.prefix_at`
  expose the exact run, stores, costs and prefix frames.
* `execute` accepts `Positions.Ready`. The postcondition `Ready` gives
  both packed arrays and every physical movement row, and `Ready.law`
  connects the returned memory to the entry walk.
* `Image.valid` checks every index and both words of each live fraction.
  `copy_at` addresses any repetition, including equal-valued occurrences.
* `release` combines the installed run and the original-input bounds.
  `Execution.no_pairs` has rate zero when either filtered axis is empty.
* `quantitative` needs only `Pending body` for the paid consumer after
  the table. Its input law reads all descriptors and arguments from RAM.
-/
namespace CVPRelease.TrialTable

open LinftySVP.Algorithm (Program State run)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule HasRate Fits alpha beta)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open TurnTable (requests encode)
open Positions (firstList secondList)
open LargeGate (Main)

variable {m n X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {P : Program} {s z : State} {ρ δ : ℝ}

/-- Read the output relative to the actual entry lists. The pointers,
counts and copy factor below all come from the entry memory. -/
theorem Execution.readback (e : Execution B c us X P s z) :
    let xs := firstList s.mem
    let ys := secondList s.mem
    let N := (s.mem 125).toNat
    let rs := requests (s.mem 131).toNat xs.length (s.mem 119).toNat ys.length N
    firstList z.mem = xs ∧ secondList z.mem = ys ∧ z.mem 125 = s.mem 125 ∧
    WordsAt z.mem (s.mem 212).toNat (encode rs) ∧ TurnTable.read z.mem = rs ∧
    z.mem 151 = ((xs.length+1+xs.length*ys.length*N:ℕ):ℤ) ∧
    ∀ {α : Type} (D : ℚ → PMF α) (H : ℚ → ℚ → PMF α) (a : α),
      TurnTable.actions z.mem D H a = FirstFold.pairPruned D H xs ys N a := by
  dsimp only
  have args := e.arrays.args
  have arr := e.image.arrays
  obtain ⟨xs,ys,num⟩ := e.arrays.values
  rw [xs,ys,num,args.coldBase,args.hotBase,e.free,List.length_map,List.length_map,
    Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨arr.values.1,arr.values.2.1,arr.args.copies.trans args.copies.symm,
    e.image.out.table,e.image.out.read_eq,e.image.out.length,
    fun D H a => e.image.out.laws arr.coldWords arr.hotWords D H a⟩

/-- A consumer may process a descriptor by its zero-based offset. Every
action is defined at that offset and every live pointer precedes the table. -/
theorem Ready.scan (h : Ready c A t x us z) (search : Warm.Search n PMF) :
    let B := (replay A x n).basis
    let v := z.mem
    (actions B t v search).length = (v 151).toNat ∧
    ((TurnTable.read v).map TurnTable.Request.kind).count 0 = 1 ∧
    ∀ k < (v 151).toNat, Valid v k (slot v k) ∧
      (actions B t v search)[k]? = some (dispatch B t v search (slot v k)) :=
  ⟨h.image.action_count t search,h.image.out.one_fallback,
    fun _ hk => ⟨h.image.valid hk,h.image.action_at t search hk⟩⟩

/-- Same-run theorem for the installed fragment. The public consumer
contract is independent of this result. -/
theorem release (fit : Fits c ρ δ) (body : Main) (S Z : Program) :
    HasRate (price c (TrialGate.start S)) (beta c) ∧
    HasRate (price c (TrialGate.start S)) (1-alpha c) ∧ HasRate (pointers c) 0 ∧
    HasRate (emptyPrice c (TrialGate.start S)) 0 ∧
    ∀ {m n} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)} {s : State},
    LinearIndependent ℚ A.col → Positions.Ready c A t x us s → s.pc = TrialGate.start S →
    let B := (replay A x n).basis
    let L := (cvpBits A t).length
    let H := compile body c S Z
    let a := (s.mem 132).toNat
    let b := (s.mem 115).toNat
    let N := (s.mem 125).toNat
    let d := a+1+a*b*N
    ∃ z, Execution B c us (s.mem 131).toNat H s z ∧ Ready c A t x us z ∧
      run H (24+15*a+20*(a*b*N)) s = PMF.pure z ∧ z.pc = start S ∧
      Guest.Placed H z.pc (body c S Z z.pc) ∧
      z.mem 150 = s.mem 212 ∧ z.mem 151 = (d:ℤ) ∧
      z.mem 212 = (((s.mem 212).toNat+3*d:ℕ):ℤ) ∧ Guest.Clean (z.mem 212).toNat z.mem ∧
      z.time ≤ s.time + price c (TrialGate.start S) n L ∧ (z.mem 212).toNat.size ≤ pointers c n L ∧
      (∀ T, walk B t z.mem c Z T = Positions.walk B t s.mem c Z T) ∧
      ((a = 0 ∨ b = 0) → z.time ≤ s.time + emptyPrice c s.pc n L) := by
  refine ⟨sharp fit _,rate fit _,pointers_rate fit,empty_rate fit _,?_⟩
  intro m n A t x us s full entry loc B L H a b N d
  obtain ⟨z,paid,pc,out,site,act,law⟩ := installed body S Z full entry loc
  obtain ⟨_,base,num,top,path,_⟩ := act.meter
  exact ⟨z,act,out,path,pc,site,base,num,top,out.clean,paid.time,out.bound,law,
    fun empty => (act.no_pairs full entry empty).2.2.1⟩

#print axioms TurnTable.text
#print axioms TurnTable.code
#print axioms text
#print axioms program
#print axioms route
#print axioms compile
#print axioms lengths
#print axioms copies_pos
#print axioms copies_bits
#print axioms layout
#print axioms width_rate
#print axioms capacity_rate
#print axioms Arrays.frontier
#print axioms Valid.interpret
#print axioms read_slot
#print axioms end_eq
#print axioms Boundary.ports_ok
#print axioms Boundary.ports_high
#print axioms Execution.readback
#print axioms Ready.scan
#print axioms Ready.law
#print axioms Execution.certificate
#print axioms Execution.prefix_at
#print axioms Execution.traffic
#print axioms execute
#print axioms installed
#print axioms release
#print axioms needed
#print axioms quantitative
#print axioms reduction
end CVPRelease.TrialTable
