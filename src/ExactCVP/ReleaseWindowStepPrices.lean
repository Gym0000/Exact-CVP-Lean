import ExactCVP.ReleaseWindowStepFlow

/-! # Widths on actual instructions, including loads, jumps and unchanged writes -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)


open GaussRAM (PriceTrace relocate)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound)

variable {pc base j k T L r d lim n h a : ℕ} {i : Instr} {P : Program} {entry z : State}
  {W : Window} {u : Memory} {q : ℕ → State} {op : ℕ → Instr} {p : Fraction} {C : Cache n}

/-- The checker certified a use immediately following every transfer.
The load cannot be the last step since its successor PC is internal. -/
theorem loaded (e : PickScan.Execution W text writes P entry z k T L)
    (tr : PriceTrace P entry z k q op) (hj : j < k)
    {a b : ℕ} (load : op j = .load a b) :
    bits ((q j).mem ((q j).mem b).toNat) ≤ (W.env 0).width := by
  obtain ⟨_, _, _, instr, fetch, _, _, next⟩ := e.data j hj _ (tr.support hj.le)
  obtain rfl : instr = op j := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
  rw [load] at next
  obtain ⟨lim, use, read, uses⟩ := next a rfl
  have move := tr.next j hj
  rw [load] at move
  have pos : (q (j+1)).pc = (q j).pc+1 := by rw [move]; rfl
  have later : j+1 < k := by
    refine lt_of_le_of_ne hj fun eq => ?_
    rw [eq, tr.finish, e.pc] at pos
    omega
  rw [← pos] at read
  have w := CenterRAM.uses_bits uses
    (e.data.bounds _ later _ (tr.support hj) (e.data _ later _ (tr.support hj)).1 _ read)
  rw [move] at w
  change bits (((q j).mem.update a ((q j).mem ((q j).mem b).toNat)) a) ≤ _ at w
  simpa using w

private theorem write_size (ok : validEdge pc i = true)
    (b : InstructionBounds lim d u (relocate base i))
    (load : ∀ x y, relocate base i = .load x y → bits (u (u y).toNat) ≤ d)
    (hit : writeTarget u (relocate base i) = some r) :
    bits (((relocate base i).exec (base+pc) u).2 r) ≤ 2*d+1 := by
  have put (x : ℕ) (v : ℤ) (dest : some x = some r) (hv : bits v ≤ 2*d+1) :
      bits ((u.update x v) r) ≤ 2*d+1 := by
    obtain rfl := Option.some.inj dest
    simpa using hv
  cases i with
  | const a v => exact put a v hit (b.2.trans (by omega))
  | add a l t => exact put a _ hit ((bits_add_bound _ _ b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | sub a l t => exact put a _ hit ((bits_sub_bound _ _ b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | mul a l t => exact put a _ hit ((AtanLoop.product_bits b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | load a p => exact put a _ hit ((load a p rfl).trans (by omega))
  | jmpPos => cases hit
  | _ => cases ok

theorem written (e : PickScan.Execution W text writes P entry z k T L)
    (code : At P entry.pc (program entry.pc))
    (tr : PriceTrace P entry z k q op) (hj : j < k)
    (hit : writeTarget (q j).mem (op j) = some r) :
    bits ((q (j+1)).mem r) ≤ 2*(W.env 0).width+1 := by
  obtain ⟨pos, i, eq, ok⟩ := fetched_edge e code tr hj
  have b := e.data.bounds j hj _ (tr.support hj.le)
    (e.data j hj _ (tr.support hj.le)).1 _ (tr.fetch j hj)
  rw [tr.next j hj]
  change bits (((op j).exec (q j).pc (q j).mem).2 r) ≤ _
  rw [eq] at hit b ⊢
  rw [pos]
  exact write_size ok b (fun _ _ h => loaded e tr hj (eq.trans h)) hit

theorem guard_size (e : PickScan.Execution W text writes P entry z k T L)
    (code : At P entry.pc (program entry.pc))
    (tr : PriceTrace P entry z k q op) (hj : j ≤ k)
    (hr : r ∈ known ((q j).pc - entry.pc)) :
    bits ((q j).mem r) ≤ 2*(W.env 0).width+1 := by
  induction j with
  | zero =>
    rw [tr.start, Nat.sub_self] at hr
    exact (List.not_mem_nil (a := r) hr).elim
  | succ j ih =>
    by_cases hit : writeTarget (q j).mem (op j) = some r
    · exact written e code tr hj hit
    obtain ⟨pos, inst, eq, ok⟩ := fetched_edge e code tr hj
    rw [tr.next j hj, eq] at hr
    have old := (known_step pos ok hr).resolve_right (by rwa [← eq])
    have keep : (q (j+1)).mem r = (q j).mem r := by
      rw [tr.next j hj]
      generalize op j = o at hit ⊢
      cases o <;> try rfl
      all_goals simp [writeTarget] at hit
      all_goals simp [LinftySVP.Algorithm.deterministicState, FasterSVP.RAM.State.advance,
        FasterSVP.RAM.Instr.exec, Finsupp.update_apply, Ne.symm hit]
    rw [keep]
    exact ih (by omega) old

private theorem price_fit {A B : ℕ} (ok : validEdge pc i = true)
    (endPC : base+154 ≤ L) (room : max lim L < 2^A) (wide : 2*d+1 ≤ B)
    (b : InstructionBounds lim d u (relocate base i))
    (load : ∀ x y, relocate base i = .load x y → bits (u (u y).toNat) ≤ d)
    (guards : ∀ r ∈ known pc, bits (u r) ≤ 2*d+1) :
    FitsPrice A B u (relocate base i) := by
  cases i with
  | jmpPos a t =>
    rw [validEdge, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    have guard := guards a (List.contains_iff_mem.mp ok.1.1.1)
    change a < lim at b
    simp [FitsPrice, relocate, pricedAddresses, operands]
    omega
  | load a p =>
    have w := load a p rfl
    have lt : lim < 2^A := (le_max_left ..).trans_lt room
    constructor
    · intro x hx
      change x ∈ [a,p,(u p).toNat] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact b.1.trans lt
      rcases List.mem_cons.mp hx with rfl | hx
      · exact b.2.1.trans lt
      rw [List.mem_singleton.mp hx]
      exact b.2.2.1.trans lt
    · simp [relocate, operands]
      exact ⟨b.2.2.2.trans (by omega), w.trans (by omega)⟩
  | const _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ =>
    simp [InstructionBounds, relocate] at b
    simp [FitsPrice, relocate, pricedAddresses, memoryAddresses, operands]
    omega
  | _ => cases ok

def Metered (P : Program) (entry z : State) (k A B : ℕ) : Prop :=
  ∃ states ops, PriceTrace P entry z k states ops ∧
    z.time = entry.time + ∑ j ∈ Finset.range k, instructionCost (states j).mem (ops j) ∧
    ∀ j < k, FitsPrice A B (states j).mem (ops j) ∧
      instructionCost (states j).mem (ops j) ≤ price A B ∧
      ∀ r, writeTarget (states j).mem (ops j) = some r →
        r ∈ writes ∧ bits ((states (j+1)).mem r) ≤ B

theorem metered (hh : h ≤ n) (e : PickScan.Execution (window a h C p) text writes P entry z k T L)
    (code : At P entry.pc (program entry.pc)) (endPC : entry.pc+154 ≤ L) :
    Metered P entry z k (addrBudget a n L) (wordBudget a n L (inputBits C p)) := by
  have addr : max (window a h C p).hi L < 2 ^ addrBudget a n L :=
    Nat.size_le.mp (addr_bound a n h L hh)
  have wide : 2*((window a h C p).env 0).width+1 ≤ wordBudget a n L (inputBits C p) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (operand_bound hh C p a)) 1
  obtain ⟨states, ops, tr, sum⟩ := e.cost
  refine ⟨states, ops, tr, sum, fun j hj => ?_⟩
  obtain ⟨_, instr, eq, ok⟩ := fetched_edge e code tr hj
  have live := (e.data j hj _ (tr.support hj.le)).1
  have b := e.data.bounds j hj _ (tr.support hj.le) live _ (tr.fetch j hj)
  have fit : FitsPrice (addrBudget a n L) (wordBudget a n L (inputBits C p))
      (states j).mem (ops j) := by
    rw [eq] at b ⊢
    exact price_fit ok endPC addr wide b (fun _ _ h => loaded e tr hj (eq.trans h))
      (fun _ hr => guard_size e code tr hj.le hr)
  exact ⟨fit, cost_le_price fit, fun r hit =>
    ⟨e.stores j hj _ (tr.support hj.le) live _ (tr.fetch j hj) r hit,
      (written e code tr hj hit).trans wide⟩⟩

#print axioms written
#print axioms guard_size
#print axioms metered

end CVPRelease.WindowStep
