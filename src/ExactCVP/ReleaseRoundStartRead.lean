import ExactCVP.ReleaseRoundStartPrefix

/-! # Dynamic access and readback at the new entry -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open TrialTable (coldPairs hotPairs copies total slot Valid Reference)
open TurnTable (requests read encode)
open GridSwitch (next upperBase)
open Positions (firstList secondList)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {X k : ℕ} {v : Memory}

theorem Stages.root_store {y : State} (e : Stages P s a b z p q f B t)
    (hy : y ∈ (run P (ColdCache.ticks m n + 2) s).support) :
    Chunks.indirect y.mem P[y.pc]? = some (.write 257 0) := by
  rw [e.cache.continue] at hy
  apply TurnStack.seen_at e.root.log _ hy
  simp [Chunks.blockLog,TurnStack.init,LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.eval,LinftySVP.Algorithm.Structured.Op.instruction,
    Chunks.indirect,Finsupp.update_apply]

/-- The extra eight instructions never revisit the Gram subroutine. -/
theorem Stages.once {i : ℕ} {y : State} (e : Stages P s a b z p q f B t)
    (hi : i ≤ ticks m n) (hy : y ∈ (run P i s).support) :
    y.pc = s.pc+64 ↔ i = ColdCache.packTicks m n+10 := by
  obtain ⟨first,middle,last⟩ := sites e.site
  by_cases early : i ≤ ColdCache.ticks m n
  · exact e.cache.once first early hy
  have large : ColdCache.packTicks m n + 10 < i := by unfold ColdCache.ticks at early; omega
  suffices low : s.pc + 239 ≤ y.pc by omega
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le early)
  rw [eq,e.cache.continue] at hy
  rw [← e.cache.next]
  by_cases root : j < 3
  · rw [← e.cache.next] at middle
    exact (Decode.confined e.root.checked.exactRun.steps e.cache.live middle root hy).1
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt root)
  have rt : b.pc = a.pc+3 := e.root.next
  rw [hl,show 3 = TurnStack.init.length from rfl,e.root.resume] at hy
  unfold ticks at hi
  rcases lt_or_eq_of_le (show l ≤ 5 by omega) with mid | done
  · have site : At P b.pc (Transfers.program links b.pc) := by rw [rt,e.cache.next]; exact last
    have := (Decode.confined (e.copy.checked.exactRun e.copy.len).steps e.root.live site mid hy).1
    omega
  · rw [done,e.copy.run_eq,PMF.mem_support_pure_iff] at hy
    rw [hy,e.copy.next,rt]
    omega

namespace Resident
variable (h : Resident B c us X v)
include h

/-- Only physical ports occur on the right of each read. Register 226
records exactly where the serialized triples stop. -/
theorem stored :
    let rs := requests (v 131).toNat (v 132).toNat (v 119).toNat (v 115).toNat (v 125).toNat
    WordsAt v (v 150).toNat (encode rs) ∧ read v = rs ∧
    (v 151).toNat = rs.length ∧ (v 226).toNat = (v 150).toNat + (encode rs).length ∧
    TurnTable.Result (v 131).toNat (v 132).toNat (v 119).toNat (v 115).toNat
      (v 125).toNat (v 150).toNat (tableView v) := by
  dsimp only
  have a := h.arrays.args
  rw [a.coldBase,a.cold,a.hotBase,a.hot,a.copies,h.table.base,h.length,h.endAt]
  simp only [Int.toNat_natCast,TurnTable.encoded_length,TurnTable.requests_length]
  exact ⟨h.table.data,h.read_eq,rfl,rfl,h.result⟩

theorem valid (hk : k < (v 151).toNat) : Valid v k (slot v k) := by
  have eq := TrialTable.read_slot hk
  rw [h.read_eq] at eq
  have a := h.arrays.args
  have cold {i : ℕ} (hi : i < (coldPairs B c).length) :
      Reference v (firstList v) i (X+2*i) := by
    refine TrialTable.reference (B := B) (d := CVP.Parameters.cold c n)
      h.arrays.values.1 h.arrays.coldWords h.arrays.high ?_ hi
    rw [h.table.base,Int.toNat_natCast]
    exact (TrialTable.layout B c X).1.le.trans (GridFilter.dest_le ..).1
  have hot {i : ℕ} (hi : i < (hotPairs B c).length) :
      Reference v (secondList v) i (upperBase B c X+2*i) := by
    refine TrialTable.reference (B := B) (d := CVP.Parameters.hot c n)
      h.arrays.values.2.1 h.arrays.hotWords (h.arrays.high.trans (GridFilter.dest_le ..).1) ?_ hi
    rw [h.table.base,Int.toNat_natCast]
    exact (TrialTable.layout B c X).2.le
  rw [Valid,a.cold,a.hot,a.copies,a.coldBase,a.hotBase]
  simp only [Int.toNat_natCast]
  rcases TrialTable.classify eq with ⟨hi,direct⟩ | middle | ⟨l,hl,idx,trial⟩
  · exact .inl ⟨hi,direct,by rw [direct]; exact cold hi⟩
  · exact .inr (.inl middle)
  · obtain ⟨rep,_,_,hi,hj⟩ := TurnTable.digits hl
    refine .inr (.inr ⟨_,_,_,hi,hj,Nat.mod_lt l rep,?_,trial,?_,?_⟩)
    · rw [Nat.div_add_mod',Nat.div_add_mod',idx]
    · rw [trial]; exact cold hi
    · rw [trial]; exact hot hj

/-- A replacement for the descriptor scan after the frontier moves. -/
theorem scan (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    (TrialTable.actions B t v search).length = (v 151).toNat ∧
    ((read v).map TurnTable.Request.kind).count 0 = 1 ∧
    ∀ k < (v 151).toNat, Valid v k (slot v k) ∧
      (TrialTable.actions B t v search)[k]? =
        some (TrialTable.dispatch B t v search (slot v k)) := by
  refine ⟨?_,by rw [← h.projected.2.2]; exact h.result.one_fallback,?_⟩
  · rw [TrialTable.actions,TurnTable.actions,TurnTable.decode,List.length_map,TurnTable.read,
      List.length_map,List.length_range]
  intro k hk
  refine ⟨h.valid hk,?_⟩
  rw [TrialTable.actions,TurnTable.actions,TurnTable.decode,List.getElem?_map,
    TrialTable.read_slot hk,Option.map_some]
  exact congrArg some ((h.valid hk).interpret (GridArgs.directCall B t RecPlan.fair v)
    (fun p => GridArgs.hotTrial B t RecPlan.fair v search (GridArgs.margin v p)) (PMF.pure 0))

theorem view_actions (t : Fin m → ℚ) (search : Warm.Search n PMF) :
    TrialTable.actions B t (tableView v) search = TrialTable.actions B t v search :=
  (h.projected.1.turns h.projected.2.1 t search).trans (h.turns t search).symm

end Resident

/-- The cursor difference is positive even for empty matrices. -/
theorem Ready.frontier (h : Ready c A t x us z) :
    z.mem 226 + ((2*(m*n+m) + (n*n+3*n+1) : ℕ):ℤ) = z.mem 212 ∧
    (∀ X l Y k N d, ¬ TurnTable.Result X l Y k N d z.mem) ∧
    ∀ Z T, TrialTable.walk (replay A x n).basis t (tableView z.mem) c Z T =
      TrialTable.walk (replay A x n).basis t z.mem c Z T := by
  refine ⟨?_,h.resident.incompatible m n h.cache.2.1,?_⟩
  · rw [h.cache.2.1,h.resident.endAt,Int.toNat_natCast,ColdCache.finish_eq,Nat.add_assoc]
    simp [add_assoc]
  · intro Z T
    rw [TrialTable.walk,h.resident.view_actions]
    rfl

#print axioms Stages.root_store
#print axioms Stages.once
#print axioms Resident.stored
#print axioms Resident.scan
#print axioms Ready.frontier
end CVPRelease.RoundStart
