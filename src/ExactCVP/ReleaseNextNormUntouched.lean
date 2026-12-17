import ExactCVP.ReleaseNextNormRuns

/-!
# A full cut never even reads either old word

An input word outside the ABI can be replaced in the proof by a magnitude
larger than every charged operand and write. If the same magnitude is
returned, no write could have reached that location, and no operand could
have read it either. A pointwise simulation transfers this fact to the
original execution, including indirect addresses. There is no marker in
the program, and the two executions need not agree on space usage.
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

open GaussRAM (PriceTrace)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Algorithm (deterministicState)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {r k B F : ℕ} {i : Instr} {q : ℕ → State} {op : ℕ → Instr}

/-- Both sources and destinations, including the actual address of a
load or store, are excluded. -/
def Untouched (P : Program) (entry : State) (k r : ℕ) :=
  AtSteps P k entry (fun m i => r ∉ memoryAddresses m i)

private theorem outside (fit : FitsPrice F B u i) (big : B < bits (u r))
    (miss : writeTarget u i ≠ some r) : r ∉ memoryAddresses u i := by
  have avoid (j : ℕ) (read : u j ∈ operands u i) : r ≠ j := by
    rintro rfl
    exact big.not_ge (fit.2 _ read)
  cases i <;> simp [writeTarget] at miss <;> simp [memoryAddresses]
  all_goals repeat' apply And.intro
  all_goals first | exact Ne.symm miss | apply avoid; simp [operands]

private theorem keep_word (miss : writeTarget u i ≠ some r) (pc : ℕ) :
    (i.exec pc u).2 r = u r := by
  cases i <;> try rfl
  all_goals simp [writeTarget] at miss
  all_goals simp [FasterSVP.RAM.Instr.exec, Finsupp.update_apply, Ne.symm miss]

private theorem large_untouched (tr : PriceTrace P entry z k q op)
    (fit : ∀ j < k, FitsPrice F B (q j).mem (op j) ∧
      ∀ d, writeTarget (q j).mem (op j) = some d → bits ((q (j+1)).mem d) ≤ B)
    (big : B < bits (z.mem r)) :
    ∀ j < k, r ∉ memoryAddresses (q j).mem (op j) := by
  have back (j : ℕ) (hj : j ≤ k) : B < bits ((q j).mem r) := by
    induction hj using Nat.decreasingInduction with
    | self => rwa [tr.finish]
    | of_succ j lt ih =>
      have miss : writeTarget (q j).mem (op j) ≠ some r :=
        fun hit => ih.not_ge ((fit j lt).2 _ hit)
      rw [tr.next j lt] at ih
      change B < bits (((op j).exec (q j).pc (q j).mem).2 r) at ih
      rwa [keep_word miss] at ih
  exact fun j hj => outside (fit j hj).1 (back j hj.le)
    (fun hit => (back (j+1) hj).not_ge ((fit j hj).2 _ hit))

private theorem simulate {pc : ℕ} (same : SameOutside {r} u v)
    (away : r ∉ memoryAddresses u i) :
    r ∉ memoryAddresses v i ∧ (i.exec pc v).1 = (i.exec pc u).1 ∧
      SameOutside {r} (i.exec pc u).2 (i.exec pc v).2 := by
  have read (a : ℕ) (ha : r ≠ a) : v a = u a :=
    same a (by simpa only [Finset.mem_singleton] using Ne.symm ha)
  have put (a : ℕ) (x : ℤ) : SameOutside {r} (u.update a x) (v.update a x) := by
    intro j hj
    simp only [Finsupp.update_apply, same j hj]
  cases i <;> simp [memoryAddresses] at away ⊢
  all_goals simp only [FasterSVP.RAM.Instr.exec, true_and]
  all_goals first
    | exact same
    | exact ⟨away, put _ _⟩
    | rw [read _ away]; exact ⟨away, rfl, same⟩
    | rw [read _ away.2.1, read _ away.2.2]; exact ⟨away, put _ _⟩
    | rw [read _ away.1, read _ away.2.1]; exact ⟨away, put _ _⟩
    | exact ⟨away, same⟩

theorem untouched_of_large {other last : State} (tr : PriceTrace P entry z k q op)
    (pc : other.pc = entry.pc) (same : SameOutside {r} other.mem entry.mem)
    (paid : WindowStep.Metered P other last k F B) (big : B < bits (last.mem r)) :
    Untouched P entry k r := by
  obtain ⟨states, ops, alt, _, prices⟩ := paid
  have off := large_untouched alt (B := B) (F := F)
    (fun j hj => ⟨(prices j hj).1, fun d hd => ((prices j hj).2.2 d hd).2⟩) big
  have matchPC (j : ℕ) (hj : j ≤ k) :
      (q j).pc = (states j).pc ∧ SameOutside {r} (states j).mem (q j).mem := by
    induction j with
    | zero => rw [tr.start, alt.start]; exact ⟨pc.symm, same⟩
    | succ j ih =>
      obtain ⟨eq, agree⟩ := ih (by omega)
      have fetch := tr.fetch j hj
      rw [eq, alt.fetch j hj] at fetch
      rw [tr.next j hj, alt.next j hj, ← Option.some.inj fetch]
      have h := simulate (pc := (states j).pc) agree (off j hj)
      change ((ops j).exec (q j).pc (q j).mem).1 = _ ∧
        SameOutside {r} _ ((ops j).exec (q j).pc (q j).mem).2
      rw [eq]
      exact h.2
  intro j hj x hx _ instr fetch
  rw [tr.path j hj.le] at hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
  obtain ⟨eq, agree⟩ := matchPC j hj.le
  rw [eq, alt.fetch j hj] at fetch
  rw [← Option.some.inj fetch]
  exact (simulate (pc := (states j).pc) agree (off j hj)).1

/-- This excludes 56 and 57 throughout the 154-word subprogram, even
inside the two scans of each candidate. -/
theorem window_untouched (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p entry.mem)
    (live : entry.halted = false) (code : At P entry.pc (WindowStep.program entry.pc))
    (lim : entry.pc+154 ≤ L)
    (paid : WindowStep.Placed a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s
      P entry z L)
    (stop : cut (Pick.suffixData (gsLengthSq A) h) s n = n-h) (hr : r = 56 ∨ r = 57) :
    Untouched P entry (WindowStep.fuel (Pick.suffixData (gsLengthSq A) h) s n) r := by
  let B := WindowStep.wordBudget a n L (WindowStep.inputBits (cache D X y) p)
  let other := {entry with mem := entry.mem.update r ((2^B : ℕ) : ℤ)}
  have same : SameOutside {r} entry.mem other.mem := SameOutside.update_singleton _ _ _
  have sub : ({r} : Finset ℕ) ⊆ WindowStep.writes := by
    rw [Finset.singleton_subset_iff, WindowStep.mem_writes]
    omega
  obtain ⟨last, out, go⟩ := WindowStep.placed (entry := other) rep full hn high hh hs val
    (x.frame high (same.mono sub)) live
  have alt := go P code L lim
  have endWord : last.mem r = other.mem r := by
    rcases hr with eq | eq
    · rw [eq]; exact (out.skipped stop).1
    · rw [eq]; exact (out.skipped stop).2
  have huge : B < bits (last.mem r) := by
    rw [endWord]
    change B < bits ((entry.mem.update r ((2^B : ℕ) : ℤ)) r)
    simp only [Finsupp.update_apply, ite_true]
    change B < (2^B : ℕ).size
    rw [Nat.size_pow]
    omega
  obtain ⟨_, _, tr, _⟩ := paid.execution.cost
  exact untouched_of_large (other := other) tr rfl (fun j hj => (same j hj).symm) alt.prices huge

#print axioms untouched_of_large
#print axioms window_untouched

end CVPRelease.NextNorm
