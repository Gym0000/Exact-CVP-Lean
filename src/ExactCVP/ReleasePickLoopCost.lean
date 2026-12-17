import ExactCVP.ReleasePickLoopWrites

/-! # Actual prices, read widths, and written widths on a single trajectory -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound)
open GaussRAM (PriceTrace relocate)

variable {pc base j k T L r d lim : ℕ} {i : Instr} {P : Program} {entry z : State}
  {W : Window} {u : Memory} {q : ℕ → State} {op : ℕ → Instr}

private theorem fit_opcode {A B : ℕ} (ok : flow pc i = true)
    (limPC : base+110 ≤ L) (room : max lim L < 2^A) (wide : 2*d+1 ≤ B)
    (b : InstructionBounds lim d u (relocate base i))
    (loads : ∀ a b, relocate base i = .load a b → bits (u (u b).toNat) ≤ d)
    (guards : ∀ r ∈ ready pc, bits (u r) ≤ 2*d+1) :
    FitsPrice A B u (relocate base i) := by
  cases i with
  | jmpPos a t =>
    rw [flow, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    have guard := guards a (List.contains_iff_mem.mp ok.1.1.1)
    change a < lim at b
    simp [FitsPrice, relocate, pricedAddresses, operands]
    omega
  | load a p =>
    have w := loads a p rfl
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

variable {m n : ℕ} {a : Fin m → Fraction} {desc : Arrays} {p : Fraction}

/-- All addresses (including branch targets and indirect addresses), all
read values (including guard and load values), and every word written are
bounded. No disjunction allowing the old value is needed for a write. -/
def Metered (P : Program) (entry z : State) (k A B : ℕ) : Prop :=
  ∃ states ops, PriceTrace P entry z k states ops ∧
    z.time = entry.time + ∑ j ∈ Finset.range k, instructionCost (states j).mem (ops j) ∧
    ∀ j < k, FitsPrice A B (states j).mem (ops j) ∧
      instructionCost (states j).mem (ops j) ≤ price A B ∧
      ∀ r, writeTarget (states j).mem (ops j) = some r →
        r ∈ writes ∧ bits ((states (j+1)).mem r) ≤ B

theorem metered (e : Execution (searchWindow a desc p n) text writes P entry z k T L)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc)) (limPC : entry.pc+110 ≤ L) :
    Metered P entry z k (addrBits desc m L)
      (wordBound (fieldBits a p) (ScalarBounds.bits n) (addrBits desc m L)) := by
  let A := addrBits desc m L
  let B := wordBound (fieldBits a p) (ScalarBounds.bits n) A
  let D := ((searchWindow a desc p n).env 0).width
  have addr : max (searchWindow a desc p n).hi L < 2 ^ A := Nat.size_le.mp (addr_le ..)
  have wide : 2*D+1 ≤ B := by
    have h : D ≤ widthBound (fieldBits a p) (ScalarBounds.bits n) + A + 2 := by
      unfold D searchWindow
      rw [width_eq]
      apply Nat.add_le_add_right
      exact Nat.add_le_add_left ((Nat.size_le_size (max_le_max_left (cells desc m)
        (Nat.zero_le L))).trans (addr_le ..)) _
    unfold B wordBound
    omega
  obtain ⟨states, ops, tr, sum⟩ := e.cost
  refine ⟨states, ops, tr, sum, fun j hj => ?_⟩
  obtain ⟨_, instr, eq, ok⟩ := source_instruction e code tr hj
  have live := (e.data j hj _ (tr.support hj.le)).1
  have b := e.data.bounds j hj _ (tr.support hj.le) live _ (tr.fetch j hj)
  have fit : FitsPrice A B (states j).mem (ops j) := by
    rw [eq] at b ⊢
    exact fit_opcode ok limPC addr wide b (fun _ _ h => load_width e tr hj (eq.trans h))
      (fun _ hr => ready_width e code tr hj.le hr)
  exact ⟨fit, cost_le_price fit, fun r hit =>
    ⟨e.stores j hj _ (tr.support hj.le) live _ (tr.fetch j hj) r hit,
      (written_width e code tr hj hit).trans wide⟩⟩

#print axioms ready
#print axioms flow
#print axioms inspect
#print axioms metered

end CVPRelease.PickLoop
