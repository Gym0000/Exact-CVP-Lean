import ExactCVP.ReleasePickLoopFlow

/-! # Sharp bounds on each physical write, including equal-value overwrites -/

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

/-- Recover the transferred word from the following multiplication,
which must be executed before the host continuation. -/
theorem load_width (e : Execution W text writes P entry z k T L)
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
  have h := CenterRAM.uses_bits uses
    (e.data.bounds _ later _ (tr.support hj) (e.data _ later _ (tr.support hj)).1 _ read)
  rw [move] at h
  change bits (((q j).mem.update a ((q j).mem ((q j).mem b).toNat)) a) ≤ _ at h
  simpa using h

private theorem write_width (ok : flow pc i = true)
    (b : InstructionBounds lim d u (relocate base i))
    (loads : ∀ a b, relocate base i = .load a b → bits (u (u b).toNat) ≤ d)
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
  | load a p => exact put a _ hit ((loads a p rfl).trans (by omega))
  | jmpPos => cases hit
  | _ => cases ok

theorem written_width (e : Execution W text writes P entry z k T L)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (tr : PriceTrace P entry z k q op) (hj : j < k)
    (hit : writeTarget (q j).mem (op j) = some r) :
    bits ((q (j+1)).mem r) ≤ 2*(W.env 0).width+1 := by
  obtain ⟨pos, i, eq, ok⟩ := source_instruction e code tr hj
  have b := e.data.bounds j hj _ (tr.support hj.le)
    (e.data j hj _ (tr.support hj.le)).1 _ (tr.fetch j hj)
  rw [tr.next j hj]
  change bits (((op j).exec (q j).pc (q j).mem).2 r) ≤ _
  rw [eq] at hit b ⊢
  rw [pos]
  exact write_width ok b (fun _ _ h => load_width e tr hj (eq.trans h)) hit

theorem ready_width (e : Execution W text writes P entry z k T L)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc))
    (tr : PriceTrace P entry z k q op) (hj : j ≤ k)
    (hr : r ∈ ready ((q j).pc - entry.pc)) :
    bits ((q j).mem r) ≤ 2*(W.env 0).width+1 := by
  induction j with
  | zero =>
    rw [tr.start, Nat.sub_self] at hr
    exact (List.not_mem_nil (a := r) hr).elim
  | succ j ih =>
    obtain ⟨pos, a, eq, ok⟩ := source_instruction e code tr hj
    rw [tr.next j hj, eq] at hr
    rcases flow_step pos ok hr with known | hit
    · by_cases write : writeTarget (q j).mem (op j) = some r
      · exact written_width e code tr hj write
      have keep : (q (j+1)).mem r = (q j).mem r := by
        rw [tr.next j hj]
        generalize op j = inst at write ⊢
        cases inst <;> try rfl
        all_goals simp [writeTarget] at write
        all_goals simp [LinftySVP.Algorithm.deterministicState, FasterSVP.RAM.State.advance,
          FasterSVP.RAM.Instr.exec, Finsupp.update_apply, Ne.symm write]
      rw [keep]
      exact ih (by omega) known
    · exact written_width e code tr hj (eq.symm ▸ hit)

#print axioms load_width
#print axioms written_width
#print axioms ready_width

end CVPRelease.PickLoop
