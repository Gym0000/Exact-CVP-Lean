import ExactCVP.ReleaseNextNormBranch

/-!
# Every scalar operand and write on the relocated trajectory

InstructionBounds does not bound jump operands. A small table of known
registers at the relative PCs of the appended text handles this case.
Only the stop bit needs to be known at its entry. The table is checked
against both outgoing edges of every jump, including both loop edges.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open GaussRAM (PriceTrace relocate)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Algorithm (deterministicState bits_add_bound bits_sub_bound bits_emod_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open VarianceRAM (LocalPrefix)

private def known : ℕ → List ℕ
  | 0 => [55]
  | 3 => [21]
  | 6 => [23]
  | 10 | 14 | 25 | 36 => [256]
  | 17 => [36]
  | 18 => [30,36]
  | 19 | 20 | 22 | 23 | 29 => [30]
  | 21 | 30 => [30,256]
  | _ => []

private def covers (regs : List ℕ) (pc : ℕ) := (known pc).all regs.contains

private def edge (pc : ℕ) : Instr → Bool
  | .jmpPos r t => (known pc).contains r && covers (known pc) (pc+1) &&
      covers (known pc) t && decide (t ≤ 37)
  | .const d _ | .add d _ _ | .sub d _ _ | .ediv d _ _ | .emod d _ _ =>
      covers (d :: known pc) (pc+1)
  | _ => false

private def inspect : ℕ → Program → Bool
  | _, [] => true
  | pc, i :: rest => edge pc i && inspect (pc+1) rest

private theorem certified : inspect 0 (CenterRAM.image guardPair) = true := rfl

variable {pc base j k r d cells L F B : ℕ} {i : Instr} {P : Program} {entry z x : State}
  {q : ℕ → State} {op : ℕ → Instr} {u : Memory}

private theorem edge_at (ok : inspect base P = true) (hit : P[pc]? = some i) :
    edge (base+pc) i = true := by
  induction P generalizing base pc with
  | nil => cases hit
  | cons a tail ih =>
    rw [inspect, Bool.and_eq_true] at ok
    cases pc with
    | zero =>
      obtain rfl := Option.some.inj hit
      exact ok.1
    | succ pc =>
      rw [show base + pc.succ = base+1+pc by omega]
      exact ih ok.2 hit

private theorem fetched (data : LocalPrefix P entry.pc (entry.pc+37) entry k cells d)
    (code : At P entry.pc (fragment ctl (lowered guardPair) entry.pc))
    (tr : PriceTrace P entry z k q op) (hj : j < k) :
    let pc := (q j).pc - entry.pc
    (q j).pc = entry.pc + pc ∧ ∃ i, op j = relocate entry.pc i ∧ edge pc i = true ∧
      InstructionBounds cells d (q j).mem (relocate entry.pc i) := by
  intro pc
  obtain ⟨live, lo, hi, _⟩ := data j hj _ (tr.support hj.le)
  have pos : (q j).pc = entry.pc + pc := by unfold pc; omega
  have lt : pc < (CenterRAM.image guardPair).length := by
    rw [CenterRAM.image, LinftySVP.Algorithm.Structured.fragment_length, guard_size]; omega
  rw [CenterRAM.image_at] at code
  have hit := code pc (by simpa using lt)
  rw [← pos, tr.fetch _ hj, List.getElem?_map, List.getElem?_eq_getElem lt] at hit
  have ok := edge_at certified (List.getElem?_eq_getElem lt)
  rw [Nat.zero_add] at ok
  have b := data.bounds j hj _ (tr.support hj.le) live _ (tr.fetch j hj)
  exact ⟨pos, _, Option.some.inj hit, ok, (Option.some.inj hit) ▸ b⟩

private theorem step_sizes (pos : x.pc = base+pc) (ok : edge pc i = true)
    (b : InstructionBounds cells d x.mem (relocate base i))
    (before : ∀ r ∈ known pc, bits (x.mem r) ≤ 2*d+1) :
    let y := deterministicState x (relocate base i)
    (∀ r, writeTarget x.mem (relocate base i) = some r → bits (y.mem r) ≤ 2*d+1) ∧
    (∀ r ∈ known (y.pc-base), bits (y.mem r) ≤ 2*d+1) := by
  have inherit {regs : List ℕ} {j r : ℕ} (h : covers regs j = true) (hr : r ∈ known j) :
      r ∈ regs := List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)
  have put (a : ℕ) (w : ℤ) (h : covers (a :: known pc) (pc+1) = true)
      (hw : bits w ≤ 2*d+1) :
      (∀ r, some a = some r → bits ((x.mem.update a w) r) ≤ 2*d+1) ∧
        ∀ r ∈ known (x.pc+1-base), bits ((x.mem.update a w) r) ≤ 2*d+1 := by
    refine ⟨fun r eq => ?_, fun r hr => ?_⟩
    · obtain rfl := Option.some.inj eq
      simpa using hw
    rw [show x.pc+1-base = pc+1 by omega] at hr
    by_cases eq : r = a
    · simpa [eq] using hw
    rw [Finsupp.update_apply, ite_eq_right eq]
    exact before r ((List.mem_cons.mp (inherit h hr)).resolve_left eq)
  cases i with
  | jmpPos a t =>
    rw [edge, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
    refine ⟨fun _ hit => (by cases hit), fun r hr => before r ?_⟩
    simp only [deterministicState, FasterSVP.RAM.State.advance, FasterSVP.RAM.Instr.exec,
      relocate] at hr
    split at hr
    · rw [Nat.add_sub_cancel_left] at hr
      exact inherit ok.1.2 hr
    · rw [show x.pc+1-base = pc+1 by omega] at hr
      exact inherit ok.1.1.2 hr
  | const a w => exact put a w ok (b.2.trans (by omega))
  | add a l t => exact put a _ ok ((bits_add_bound _ _ b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | sub a l t => exact put a _ ok ((bits_sub_bound _ _ b.2.2.2.1 b.2.2.2.2).trans (by omega))
  | ediv a l t =>
    exact put a (x.mem l / x.mem t) ok ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans
      (b.2.2.2.1.trans (by omega)))
  | emod a l t =>
    exact put a (x.mem l % x.mem t) ok ((bits_emod_bound ..).trans
      ((Nat.add_le_add b.2.2.2.1 b.2.2.2.2).trans (by omega)))
  | _ => cases ok

private theorem step_price (ok : edge pc i = true) (endPC : base+37 ≤ L)
    (room : max cells L < 2^F) (wide : 2*d+1 ≤ B)
    (b : InstructionBounds cells d u (relocate base i))
    (before : ∀ r ∈ known pc, bits (u r) ≤ 2*d+1) :
    FitsPrice F B u (relocate base i) := by
  cases i with
  | jmpPos a t =>
    rw [edge, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    have guard := before a (List.contains_iff_mem.mp ok.1.1.1)
    change a < cells at b
    simp [FitsPrice, relocate, pricedAddresses, operands]
    omega
  | const _ _ | add _ _ _ | sub _ _ _ | ediv _ _ _ | emod _ _ _ =>
    simp [InstructionBounds, relocate] at b
    simp [FitsPrice, relocate, pricedAddresses, memoryAddresses, operands]
    omega
  | _ => cases ok

/-- Direct data and transfer costs at all fetched scalar instructions.
The word bound also holds when a write happens to repeat an old value. -/
theorem tail_prices (data : LocalPrefix P entry.pc (entry.pc+37) entry k cells d)
    (code : At P entry.pc (fragment ctl (lowered guardPair) entry.pc))
    (tr : PriceTrace P entry z k q op) (bit : bits (entry.mem 55) ≤ 2*d+1)
    (endPC : entry.pc+37 ≤ L) (room : max cells L < 2^F) (wide : 2*d+1 ≤ B)
    (hj : j < k) :
    FitsPrice F B (q j).mem (op j) ∧
      ∀ r, writeTarget (q j).mem (op j) = some r → bits ((q (j+1)).mem r) ≤ B := by
  have sizes (t : ℕ) (ht : t ≤ k) :
      ∀ r ∈ known ((q t).pc - entry.pc), bits ((q t).mem r) ≤ 2*d+1 := by
    induction t with
    | zero =>
      rw [tr.start, Nat.sub_self]
      simpa only [known, List.mem_singleton, forall_eq] using bit
    | succ t ih =>
      obtain ⟨pos, a, eq, ok, b⟩ := fetched data code tr ht
      rw [tr.next _ ht, eq]
      exact (step_sizes pos ok b (ih (by omega))).2
  obtain ⟨pos, a, eq, ok, b⟩ := fetched data code tr hj
  have before := sizes j hj.le
  rw [tr.next j hj, eq]
  exact ⟨step_price ok endPC room wide b before,
    fun r hit => ((step_sizes pos ok b before).1 r hit).trans wide⟩

#print axioms certified
#print axioms tail_prices

end CVPRelease.NextNorm
