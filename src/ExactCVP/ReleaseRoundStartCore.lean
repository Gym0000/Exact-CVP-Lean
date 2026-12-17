import ExactCVP.ReleaseRoundStartGate

/-! # Supplying the round interface from physical memory

The client chooses the width, top and future allocation fees. These
parameters never occur in the emitted code. The source for every direct,
paired and fallback action is exactly the state at the new entry PC.
-/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)
open CVP.Parameters (labels)
open RoundImage (Core Base Tail Start)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {Z : Program} {T : ℕ → ℕ} {w G : ℕ} {growth : TrialFold.Fees}

def baseWidth : Cost := fun n L => scoreWidth n L + FilterWidths.width n L + n

theorem baseWidth_rate : HasRate baseWidth 0 :=
  (score_rate.add FilterWidths.width_rate).add LinkRate.rank_rate

theorem pair_bits (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n)
    (c : Schedule) (q : Grid.Width) (hq : q ∈ coldPairs (replay A x n).basis c ++
      hotPairs (replay A x n).basis c) :
    q.1.size ≤ FilterWidths.width n (cvpBits A t).length ∧
    q.2.size ≤ FilterWidths.width n (cvpBits A t).length := by
  have mem : q ∈ FilterWidths.grid A x := by
    rcases List.mem_append.mp hq with h | h <;> exact (List.mem_filter.mp h).1
  have bound := (GridFilter.field_le (FilterWidths.top A t x) mem).trans
    (FilterWidths.grid_bound full t x).2
  simp only [WindowStep.inputBits,max_le_iff,GridFilter.fraction,Setup.bits_nat] at bound
  exact bound.2.2

/-- A parameterized interface, leaving the client's growth policy open. -/
noncomputable def core (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (z : State) (Z : Program) (T : ℕ → ℕ) (w G : ℕ) (growth : TrialFold.Fees) : Core m n :=
  let B := (replay A x n).basis
  let X := (z.mem 131).toNat
  { B := B, t := t, c := c, Z := Z, T := T, inputLength := (cvpBits A t).length
    change := (replay A x n).change, transform := (z.mem 245).toNat
    matrix := (z.mem 221).toNat, target := (z.mem 222).toNat
    refs := ⟨X,upperBase B c X,coldPairs B c,hotPairs B c,copies c n,labels c n⟩
    source := z.mem, floor := (z.mem 212).toNat, top := G, width := w, growth := growth }

theorem law_eq (r : Core m n) :
    RoundImage.law r = TrialTable.walk r.B r.t r.source r.c r.Z r.T := rfl

namespace Ready
variable (h : Ready c A t x us z)
include h

theorem change :
    265 ≤ (z.mem 245).toNat ∧
    TurnWinner.ChangeAt (cvpBits A t).length (z.mem 212).toNat (z.mem 245).toNat
      (replay A x n).change z.mem := by
  obtain ⟨s,d,g,_,src,orig,out,_⟩ := h.previous
  have head := orig.header
  have flags := head.flags
  have layout := flags.lay
  have room := head.room
  have old := head.old
  have lo := (ColdCache.grid_high layout x).1
  have matrix := layout.matrix
  have endAt := layout.transformation
  obtain ⟨r,k,l⟩ := ColdCache.order c A x g
  have free := src.free
  have finish := ColdCache.finish_eq (s.mem 212).toNat m n
  rw [flags.bank.change,out.cursor,Int.toNat_natCast,Int.toNat_natCast]
  exact ⟨by omega,layout.changeHigh,by omega,flags.bank.rank,flags.bank.length,
    flags.bank.change,flags.coeff⟩

theorem layout :
    let B := (replay A x n).basis
    let X := (z.mem 131).toNat
    let F := (z.mem 212).toNat
    265 ≤ X ∧ 265 ≤ next B c X ∧ next B c X + 3*total B c ≤ F := by
  intro B X F
  have cold : 265 ≤ X := by
    obtain ⟨_,_,g,_,_,orig,_⟩ := h.previous
    obtain ⟨a,b,_⟩ := ColdCache.order c A x g
    unfold X
    rw [orig.lists.coldBase,Int.toNat_natCast]
    exact orig.high.trans (a.trans b)
  have last : (z.mem 226).toNat ≤ F := by
    unfold F
    rw [h.cache.2.1,Int.toNat_natCast,ColdCache.finish_eq]
    omega
  rw [h.resident.endAt,Int.toNat_natCast] at last
  exact ⟨cold,cold.trans (GridSwitch.nextBound ..).1,last⟩

theorem base (full : LinearIndependent ℚ A.col)
    (wide : baseWidth n (cvpBits A t).length ≤ w) (fallback : n ≤ growth.fallback)
    (Z : Program) (T : ℕ → ℕ) (G : ℕ) :
    Base (core c A t x z Z T w G growth) := by
  let B := (replay A x n).basis
  let X := (z.mem 131).toNat
  have wire : (cvpBits B t).length ≤ w := (ColdCache.wire full t x).trans
    (show scoreWidth n (cvpBits A t).length ≤ w by unfold baseWidth at wide; omega)
  have score : TurnWinner.Data (z.mem 212).toNat w (z.mem 221).toNat (z.mem 222).toNat B t z.mem := by
    obtain ⟨_,_,_,_,_,_,out,_⟩ := h.previous
    rw [out.cursor,out.resident.matrixPtr,out.resident.targetPtr,Int.toNat_natCast,
      Int.toNat_natCast,Int.toNat_natCast]
    exact out.score wire
  obtain ⟨lo,_,endAt⟩ := h.layout
  obtain ⟨left,right⟩ := TrialTable.layout B c X
  have hot : X ≤ upperBase B c X := Nat.le_add_right ..
  have bound : next B c X ≤ (z.mem 212).toNat := Nat.le_of_add_right_le endAt
  have tab := h.resident.table
  refine ⟨score,h.change.2,h.change.1,lo,lo.trans hot,
    left.le.trans ((Nat.le_of_add_right_le right.le).trans bound),right.le.trans bound,
    tab.cold,tab.hot,h.resident.rows.registers.1.counters.tags,?_,?_,?_,fallback⟩
  · have := GridArgs.nested c n
    exact (Setup.size_self (labels c n)).trans (show labels c n ≤ w by unfold baseWidth at wide; omega)
  · change bits (z.mem 220) ≤ w
    rw [h.cache.2.2.2.2]
    exact (CacheRAM.wire_den B t).2.trans wire
  · intro q hq
    have cap : FilterWidths.width n (cvpBits A t).length ≤ w := by unfold baseWidth at wide; omega
    obtain ⟨l,r⟩ := pair_bits full t x c q hq
    exact ⟨l.trans cap,r.trans cap⟩

theorem start (full : LinearIndependent ℚ A.col)
    (wide : baseWidth n (cvpBits A t).length ≤ w) (fallback : n ≤ growth.fallback)
    (room : (z.mem 212).toNat +
      ((TurnTable.read z.mem).map (TrialFold.fee growth)).sum ≤ G)
    (Z : Program) (T : ℕ → ℕ) :
    Start (core c A t x z Z T w G growth) z.pc z := by
  let r := core c A t x z Z T w G growth
  have entry := h.addresses.2.2.2.2
  refine ⟨h.base full wide fallback Z T G,rfl,h.live,h.well,?_,entry.cursor,h.clean,?_⟩
  · refine ⟨next r.B c r.refs.X,⟨fun _ _ => rfl,fun _ _ _ => rfl,rfl⟩,h.layout.2.1,?_,
      h.resident.table⟩
    have len : r.script.length = total r.B c := TurnTable.requests_length ..
    change next r.B c r.refs.X + 3*r.script.length ≤ r.floor
    rw [len]
    exact h.layout.2.2
  · rw [h.resident.read_eq] at room
    exact room

theorem round_law (prev : TrialTable.Ready c A t x us s) (Z : Program) (T : ℕ → ℕ)
    (w G : ℕ) (growth : TrialFold.Fees) :
    RoundImage.law (core c A t x z Z T w G growth) =
      TrialTable.walk (replay A x n).basis t s.mem c Z T := h.law prev Z T

end Ready

#print axioms baseWidth
#print axioms baseWidth_rate
#print axioms pair_bits
#print axioms law_eq
#print axioms Ready.change
#print axioms Ready.base
#print axioms Ready.start
#print axioms Ready.round_law
end CVPRelease.RoundStart
