import ExactCVP.ReleaseSpineRAMTests

/-! # Exact price sums, indirect operands and writes in a placed program -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
variable {b j k : ℕ} {u : Memory} {entry z : State} {P : Program}

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_emod_bound)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open VarianceRAM (valid transferReg LocalPrefix)
open GaussRAM (PriceTrace)
variable {A' B H pc r : ℕ} {op : Instr} {states : ℕ → State} {ops : ℕ → Instr}
  {E : Finset ℕ}

/-- All data moved indirectly is used by the immediately following
arithmetic operation. This also controls a store that happens to write
the same value that was already present in the destination cell. -/
theorem moved_word (tr : PriceTrace P entry z k states ops)
    (data : LocalPrefix P entry.pc z.pc entry k H b) (hj : j < k)
    (move : transferReg (ops j) = some r) :
    bits (((ops j).exec (states j).pc (states j).mem).2 r) ≤ b := by
  obtain ⟨_, _, _, i, fetch, _, _, next⟩ := data j hj _ (tr.support hj.le)
  obtain rfl : i = ops j := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
  obtain ⟨lim, use, read, check⟩ := next r move
  have pc : (states (j+1)).pc = (states j).pc+1 := by
    rw [tr.next j hj]
    generalize ops j = i at move ⊢
    cases i <;> first | rfl | cases move
  have lt : j+1 < k := by
    refine lt_of_le_of_ne hj fun e => ?_
    rw [e, tr.finish] at pc
    omega
  rw [← pc] at read
  have small := CenterRAM.uses_bits check
    (data.bounds _ lt _ (tr.support hj) (data _ lt _ (tr.support hj)).1 _ read)
  rw [tr.next _ hj] at small
  exact small

theorem local_price (room : H < 2^A') (wide : 2*b+1 ≤ B)
    (data : InstructionBounds H b u op) (guards : jumpOK A' B u op)
    (move : ∀ r, transferReg op = some r → bits ((op.exec pc u).2 r) ≤ b) :
    FitsPrice A' B u op := by
  cases op with
  | jmpPos r t =>
    obtain ⟨target, test⟩ := guards r t rfl
    change r < H at data
    simp [FitsPrice, pricedAddresses, operands]
    omega
  | load a y =>
    have word : bits (u (u y).toNat) ≤ b := by
      have h := move a rfl
      simpa [FasterSVP.RAM.Instr.exec] using h
    constructor
    · intro x hx
      change x ∈ [a,y,(u y).toNat] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact data.1.trans room
      · exact data.2.1.trans room
      · exact data.2.2.1.trans room
    · simp [operands]
      exact ⟨data.2.2.2.trans (by omega), word.trans (by omega)⟩
  | store p r =>
    have word : bits (u r) ≤ b := by
      have h := move r rfl
      simpa [FasterSVP.RAM.Instr.exec, Finsupp.update_apply] using h
    constructor
    · intro x hx
      change x ∈ [p,r,(u p).toNat] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact data.1.trans room
      · exact data.2.1.trans room
      · exact data.2.2.1.trans room
    · simp [operands]
      exact ⟨data.2.2.2.trans (by omega), word.trans (by omega)⟩
  | const _ _ | add _ _ _ | sub _ _ _ | mul _ _ _ | ediv _ _ _ | emod _ _ _ | randBit _ =>
    simp [InstructionBounds] at data
    simp [FitsPrice, pricedAddresses, memoryAddresses, operands]
    omega
  | halt => simp [FitsPrice, pricedAddresses, memoryAddresses, operands]

theorem local_write (ok : valid op = true) (data : InstructionBounds H b u op)
    (move : ∀ r, transferReg op = some r → bits ((op.exec pc u).2 r) ≤ b)
    (hit : writeTarget u op = some r) :
    bits ((op.exec pc u).2 r) ≤ 2*b+1 := by
  have put (x : ℕ) (v : ℤ) (dest : some x = some r) (hv : bits v ≤ 2*b+1) :
      bits ((u.update x v) r) ≤ 2*b+1 := by
    obtain rfl := Option.some.inj dest
    simpa using hv
  cases op with
  | const a v => exact put a v hit (data.2.trans (by omega))
  | add a l t => exact put a _ hit ((bits_add_bound _ _ data.2.2.2.1 data.2.2.2.2).trans (by omega))
  | sub a l t => exact put a _ hit ((bits_sub_bound _ _ data.2.2.2.1 data.2.2.2.2).trans (by omega))
  | mul a l t => exact put a _ hit ((AtanLoop.product_bits data.2.2.2.1 data.2.2.2.2).trans (by omega))
  | ediv a l t =>
    have h : bits (u l / u t) ≤ bits (u l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact put a _ hit ((h.trans data.2.2.2.1).trans (by omega))
  | emod a l t =>
    exact put a (u l % u t) hit ((bits_emod_bound ..).trans
      ((Nat.add_le_add data.2.2.2.1 data.2.2.2.2).trans (by omega)))
  | load a y =>
    obtain rfl : a = r := Option.some.inj hit
    exact (move _ rfl).trans (by omega)
  | store p a =>
    have h : bits (u a) ≤ b := by
      simpa [FasterSVP.RAM.Instr.exec, Finsupp.update_apply] using move a rfl
    exact put (u p).toNat (u a) hit (h.trans (by omega))
  | jmpPos => cases hit
  | _ => cases ok

/-- The sum is a sum of the actual machine costs, including all guard,
store, reload and transfer instructions. The prefix equation is also exact. -/
def Metered (P : Program) (entry z : State) (k A' B : ℕ) (E : Finset ℕ) : Prop :=
  ∃ states ops, PriceTrace P entry z k states ops ∧
    z.time = entry.time + ∑ i ∈ Finset.range k, instructionCost (states i).mem (ops i) ∧
    (∀ j ≤ k, (states j).time = entry.time +
      ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
    ∀ j < k, FitsPrice A' B (states j).mem (ops j) ∧
      instructionCost (states j).mem (ops j) ≤ price A' B ∧
      ∀ r, writeTarget (states j).mem (ops j) = some r →
        r ∈ E ∧ bits ((states (j+1)).mem r) ≤ B

theorem metered (data : LocalPrefix P entry.pc z.pc entry k H b)
    (path : run P k entry = PMF.pure z) (wr : WritePrefix P entry k E)
    (guards : AtSteps P k entry (jumpOK A' B)) (room : H < 2^A') (wide : 2*b+1 ≤ B) :
    Metered P entry z k A' B E := by
  obtain ⟨q, op, tr⟩ := data.trace path
  refine ⟨q, op, tr, tr.time, ?_, fun j hj => ?_⟩
  · intro j hj
    induction j with
    | zero => simp [tr.start]
    | succ i ih =>
      rw [tr.next i hj, Finset.sum_range_succ, ← Nat.add_assoc, ← ih (by omega)]
      rfl
  have h := data j hj _ (tr.support hj.le)
  obtain ⟨live, _, _, i, fetch, valid, bounds, _⟩ := h
  obtain rfl : i = op j := Option.some.inj (fetch.symm.trans (tr.fetch j hj))
  have test := guards j hj _ (tr.support hj.le) live _ (tr.fetch j hj)
  have use := fun r e => moved_word (r := r) tr data hj e
  have fit := local_price room wide bounds test use
  refine ⟨fit, cost_le_price fit, fun r hit =>
    ⟨wr j hj _ (tr.support hj.le) live _ (tr.fetch j hj) r hit, ?_⟩⟩
  rw [tr.next j hj]
  exact (local_write valid bounds use hit).trans wide

theorem Metered.fetch (e : Metered P entry z k A' B E)
    (hj : j < k) {v : State} (hv : v ∈ (run P j entry).support)
    (get : P[v.pc]? = some op) :
    FitsPrice A' B v.mem op ∧ instructionCost v.mem op ≤ price A' B ∧
      ∀ r, writeTarget v.mem op = some r →
        r ∈ E ∧ bits ((op.exec v.pc v.mem).2 r) ≤ B := by
  obtain ⟨q, ops, tr, _, _, costs⟩ := e
  rw [tr.path _ hj.le] at hv
  obtain rfl : v = q j := (PMF.mem_support_pure_iff _ _).mp hv
  obtain rfl : op = ops j := Option.some.inj (get.symm.trans (tr.fetch _ hj))
  have h := costs j hj
  rw [tr.next _ hj] at h
  exact h

#print axioms local_price
#print axioms local_write
#print axioms metered
#print axioms Metered.fetch

end CVPRelease.SpineRAM
