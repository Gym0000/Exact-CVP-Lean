import ExactCVP.ReleaseGroupLoadRun

/-! # Cost uniform over all chosen keys -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {w l : ℕ} {X Y : IntTable l m}

/-- The computation of these widths is logical. Only the selected rows are
scanned by the automatic deduplicators. -/
theorem selected_width (C : Cleared m n) (A : IntTable u n) (h : Coeff n)
    (p : Pairs raw.length u) (d : Coeff n) :
    let ids := sliceIDs raw d p
    max (dataWidth (mids C A h ids)) (dataWidth (deltas C A ids)) ≤ sourceWidth C A h p := by
  apply le_trans _ (le_max_left ..)
  apply max_le_max
  · exact DedupPayload.dataWidth_le_iff.mpr fun i =>
      DedupPayload.dataWidth_fits (mids C A h p) ((GroupSlice.positions raw d).get i)
  · exact DedupPayload.dataWidth_le_iff.mpr fun i =>
      DedupPayload.dataWidth_fits (deltas C A p) ((GroupSlice.positions raw d).get i)

def rate (m w : ℕ) := 15 + (16*m+61) + (303 + 13*(w+w) + 66*m + 65*((w+w+2)*m))

def price (m w a : ℕ) :=
  1 + 3*(a+5) + Nat.pow (w*m + m + w + w + 2*(a+5) + 3) 2

def polynomial (m w a : ℕ) := price m w a * rate m w

theorem ticks_le (le : max (dataWidth X) (dataWidth Y) ≤ w) :
    ticks X Y ≤ (l+1)*rate m w := by
  have small := DualDedup.pipeline_linear X Y
  have le' : DualDedup.pipelineRate m (dataWidth X) (dataWidth Y) ≤
      (16*m+61) + (303 + 13*(w+w) + 66*m + 65*((w+w+2)*m)) := by
    rw [DualDedup.pipelineRate, DualDedup.rate_eq]
    have := Nat.mul_le_mul_right m (show dataWidth X + dataWidth Y + 2 ≤ w+w+2 by omega)
    omega
  have cap := small.trans (Nat.mul_le_mul_left (l+1) le')
  rw [ticks, rate, Nat.add_assoc 15, Nat.mul_add]
  omega

theorem Space.address_le (space : Space b r g m) (len : l ≤ r) (pc : ℕ) :
    addressBits (max (b.next r l m) (pc+779)) ≤ addressBits (max b.F pc)+5 := by
  have := space.high
  have := space.work_le
  have next : b.next r l m ≤ 8*b.work r m := DualDedup.finish_le (space.dual len)
  have cap : max (b.next r l m) (pc+779) ≤ 32 * max b.F pc := by omega
  apply Nat.size_le.mpr
  change _ < 2^((max b.F pc).size + 5)
  rw [pow_add, show (2:ℕ)^5 = 32 by decide, Nat.mul_comm _ 32]
  exact cap.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide))

theorem charge_le (space : Space b r g m) (len : l ≤ r)
    (le : max (dataWidth X) (dataWidth Y) ≤ w) (bound : k ≤ ticks X Y) (pc : ℕ) :
    (pipelineWindow (b.work r m) X Y w).unit (pc+779) * k ≤
      (l+1)*polynomial m w (addressBits (max b.F pc)) := by
  let U := pipelineWindow (b.work r m) X Y w
  have dual := space.dual len
  have pass := DualDedup.pass_layout (W := U) dual.mid dual.pairs
    (DualDedup.le_advance (advance (b.work r m) l m) l m)
  have sized : U.width ≤ max (DistinctRows.width l m w) w :=
    max_le_max (DualDedup.width_mono le) le_rfl
  apply (DedupPayload.charge_le pass sized (bound.trans (ticks_le le)) (pc+779)).trans
  have cap : addressBits (max U.hi (pc+779)) ≤ addressBits (max b.F pc)+5 :=
    space.address_le len pc
  rw [polynomial, Nat.mul_left_comm (l+1), DedupPayload.bitCost, price, DistinctRows.wordBound]
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem Visit.linear (o : Visit W b j raw d C A h p s z k) :
    k ≤ ((selectPairs raw d).length+1)*rate m (sourceWidth C A h p) := by
  rw [← GroupSlice.positions_length]
  exact o.bound.trans (ticks_le (selected_width C A h p d))

/-- This fee is valid uniformly for entry PCs at most pc. -/
def fee (b : Bases) (C : Cleared m n) (A : IntTable u n) (h : Coeff n)
    (p : Pairs r u) (pc : ℕ) :=
  polynomial m (sourceWidth C A h p) (addressBits (max b.F pc))

theorem fee_mono {pc L : ℕ} {ids : Pairs r u} (le : pc ≤ L) :
    fee b C A h ids pc ≤ fee b C A h ids L := by
  have ha : addressBits (max b.F pc) ≤ addressBits (max b.F L) :=
    Nat.size_le_size (max_le_max le_rfl le)
  unfold fee polynomial price
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem visit_price (o : Visit (window b raw d C A h p) b j raw d C A h p s z k) (pc : ℕ) :
    (window b raw d C A h p).unit (pc+779) * k ≤
      OnlineLimit.preparation raw (fee b C A h p pc) d := by
  rw [OnlineLimit.preparation, ← GroupSlice.positions_length]
  exact charge_le o.entry.high.space (GroupSlice.positions_le ..)
    (selected_width C A h p d) o.bound pc

/-- The traversal budget counts repeated occurrences once each. -/
theorem total_price (b : Bases) (C : Cleared m n) (A : IntTable u n) (h : Coeff n)
    (raw : List (Pair n)) (p : Pairs raw.length u) (pc : ℕ) :
    ((chosen raw).map (OnlineLimit.preparation raw (fee b C A h p pc))).sum ≤
      2*raw.length*fee b C A h p pc :=
  OnlineLimit.overhead ..

#print axioms polynomial
#print axioms fee
#print axioms ticks_le
#print axioms Space.address_le
#print axioms charge_le
#print axioms Visit.linear
#print axioms visit_price
#print axioms total_price

end CVPRelease.GroupLoad
