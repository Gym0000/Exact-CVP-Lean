import ExactCVP.ReleaseTabSelectWords

/-! Transfer the comparison run to the caller, instruction by instruction. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm (Instr step run_one run_add deterministicState instructionCost space
  bits_add_bound bits_sub_bound bits_emod_bound step_deterministic)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

namespace Transfer

def padded (pc : ℕ) : Program := List.replicate pc .halt ++ program pc

theorem padded_at (pc : ℕ) : At (padded pc) pc (program pc) := by
  intro j _
  simp [padded, List.getElem?_append_right]

theorem fetch {P : Program} {pc i : ℕ} {op : Instr}
    (code : At P pc (program pc)) (ok : op ≠ .halt)
    (src : (padded pc)[i]? = some op) : P[i]? = some op := by
  have lo : pc ≤ i := by
    by_contra! lt
    rw [padded, List.getElem?_append_left (by simpa using lt)] at src
    simp [lt] at src
    exact ok src.symm
  have hi := List.getElem?_eq_some_iff.mp src
  have bound := hi.choose
  rw [padded, List.length_append, List.length_replicate] at bound
  have cut := code (i-pc) (by omega)
  rw [Nat.add_sub_of_le lo] at cut
  simpa [padded, List.getElem?_append_right, lo, ← cut] using src

/-- A complete run in the padded context, with a total clock bound. -/
structure Trial (a z : State) (steps cells d T : ℕ) : Prop where
  live : a.halted = false
  last : z.halted = false
  pc : z.pc = a.pc+441
  law : run (padded a.pc) steps a = PMF.pure z
  clock : z.time ≤ a.time + T
  bounds : PrefixBounds (padded a.pc) a steps cells d
  ordinary : ∀ i < steps, ∀ b ∈ (run (padded a.pc) i a).support,
    ∃ op, (padded a.pc)[b.pc]? = some op ∧ QueryRAM.ordinary op = true

/-- A single original-prefix witness works in every caller. -/
structure Replay (a x b v : State) (i d T : ℕ) : Prop where
  original : ∀ P, At P x.pc (program x.pc) → run P i x = PMF.pure v
  trial : run (padded a.pc) i a = PMF.pure b
  aligned : a.pc = x.pc
  pc : b.pc = v.pc
  live : v.halted = false
  cells : Related x.mem v.mem b.mem d T

variable {a x b v z : State} {i j cells d T : ℕ}

theorem deterministic {P : Program} {op : Instr} (live : a.halted = false)
    (atPC : P[a.pc]? = some op) (ok : QueryRAM.ordinary op = true) :
    run P 1 a = PMF.pure (deterministicState a op) := by
  rw [run_one]
  exact step_deterministic _ _ _ live atPC (by rintro rfl; contradiction)
    (by intro addr; rintro rfl; contradiction)

theorem Replay.advance (r : Replay a x b v i d T) (t : Trial a z j cells d T)
    (lt : i < j) :
    (∃ b' v', Replay a x b' v' (i+1) d T) ∧
    ∀ P, At P x.pc (program x.pc) → ∀ op, P[v.pc]? = some op →
      ∀ value ∈ operands v.mem op, bits value ≤ 2*d+1 := by
  have mem : b ∈ (run (padded a.pc) i a).support := by rw [r.trial]; simp
  have alive := MatVec.live_prefix t.law t.last lt.le mem
  obtain ⟨op, here, ok⟩ := t.ordinary i lt b mem
  have atPC (P : Program) (code : At P x.pc (program x.pc)) : P[v.pc]? = some op := by
    rw [← r.pc]
    exact fetch (pc := a.pc) (by rw [r.aligned]; exact code) (by rintro rfl; contradiction) here
  have next : run (padded a.pc) (i+1) a = PMF.pure (deterministicState b op) := by
    rw [run_add, r.trial, PMF.pure_bind, deterministic alive here ok]
  have support : deterministicState b op ∈ (run (padded a.pc) (i+1) a).support := by
    rw [next]; simp
  have price := (QueryRAM.prefix_word t.law t.clock lt support 0).1
  change b.time + instructionCost b.mem op ≤ a.time + T at price
  have first := (QueryRAM.run_word mem 0).1
  obtain ⟨same, after, words⟩ := r.cells.exec b.pc op
    (t.bounds i lt b mem alive op here) (by omega)
  refine ⟨⟨_, deterministicState v op, ?_, next, r.aligned, ?_, rfl, ?_⟩, ?_⟩
  · intro P code
    rw [run_add, r.original P code, PMF.pure_bind, deterministic r.live (atPC P code) ok]
  · change (op.exec b.pc b.mem).1 = (op.exec v.pc v.mem).1
    rw [← r.pc, same]
  · change Related x.mem (op.exec v.pc v.mem).2 (op.exec b.pc b.mem).2 d T
    rw [← r.pc]
    exact after
  · intro P code op' execution
    rw [Option.some.inj (execution.symm.trans (atPC P code))]
    exact words

theorem Trial.replay (t : Trial a z j cells d T) (pc : a.pc = x.pc)
    (live : x.halted = false) (start : Related x.mem x.mem a.mem d T)
    (le : i ≤ j) : ∃ b v, Replay a x b v i d T := by
  induction i with
  | zero => exact ⟨a, x, fun _ _ => rfl, rfl, pc, pc, live, start⟩
  | succ i ih =>
    obtain ⟨b, v, r⟩ := ih (by omega)
    exact (r.advance t le).1

/-- An earlier return in the comparison run would leave the original
execution fetching past the end of the padded fragment. -/
theorem Trial.long_enough {W : Window} {m : Memory} {E : Finset ℕ}
    (t : Trial a z j cells d T) (pc : a.pc = x.pc)
    (live : x.halted = false) (start : Related x.mem x.mem a.mem d T)
    (actual : Edge.ExactRun W selector x.mem m i E) : i ≤ j := by
  by_contra! early
  obtain ⟨b, v, r⟩ := t.replay pc live start le_rfl
  have same : b = z := (PMF.mem_support_pure_iff _ _).mp
    (show b ∈ (PMF.pure z).support by rw [← t.law, r.trial]; simp)
  have endPC : v.pc = (padded x.pc).length := by
    rw [← r.pc, same, t.pc, pc, padded, List.length_append, List.length_replicate, program_length]
  have mem : v ∈ (run (padded x.pc) j x).support := by
    rw [r.original _ (padded_at x.pc)]; simp
  obtain ⟨_, _, fetch⟩ := MatVec.fetch_local actual rfl live (padded_at x.pc) j early v mem
  rw [List.getElem?_eq_none endPC.ge] at fetch
  contradiction

#print axioms padded
#print axioms padded_at
#print axioms Replay.advance
#print axioms Trial.long_enough

end Transfer
end CVPRelease.TabSelect
