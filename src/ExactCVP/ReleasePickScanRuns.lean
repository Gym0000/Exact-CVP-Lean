import ExactCVP.ReleasePickScanPlaced

/-! # Placement with intrinsic input sizes, and re-entry -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {b : ℕ} {entry : State}

/-- These windows need no supplied size bound for any temporary. -/
def scanWindow (a : Fin m → Fraction) (d : Arrays) (b : ℕ) (p : Fraction) :=
  window d m (scanWidth (scanBits a b p))

def pairWindow (a : Fin m → Fraction) (d : Arrays) (p : Fraction) (n i : ℕ) :=
  window d m (pairWidth (pairBits a p n i))

theorem scan_intrinsic (sep : Apart d m scanWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s) (h : Input a d b p u) :
    Runs (scanWindow a d b p) scan u (scanTicks (Pick.visits (Pick.scan xs b s))) scanWrites
      (fun v => v 20 = ((Pick.scan xs b s).val : ℤ) ∧ v 21 = 0 ∧ Input a d b p v) :=
  scan_run (tight ..) le_rfl sep hx hs h

theorem pair_intrinsic (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s) (h : PairInput a d p n i u) :
    Runs (pairWindow a d p n i) pair u (visitsCost xs s n i) pairWrites
      (fun v => Output xs s n i v ∧ PairInput a d p n i v) :=
  pair_run (tight ..) le_rfl sep hx hs h

/-- Both the host code before the scan and the continuation are arbitrary. -/
theorem scan_placed (sep : Apart d m scanWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p entry.mem) (live : entry.halted = false) :
    ∃ z fuel, (z.mem 20 = ((Pick.scan xs b s).val : ℤ) ∧ z.mem 21 = 0 ∧
      Input a d b p z.mem) ∧
      ∀ P, At P entry.pc (fragment ctl (lowered scan) entry.pc) →
        ∀ L, entry.pc+26 ≤ L → Execution (scanWindow a d b p) scan scanWrites
          P entry z fuel (scanTicks (Pick.visits (Pick.scan xs b s))) L := by
  apply placed scan_checked _ _ (scan_intrinsic sep hx hs h) live
  · rw [scan_size]
    change 26 ≤ cells d m
    unfold cells
    omega
  · intro r hit
    rw [mem_scan] at hit
    omega

/-- The same 68 instructions work for every index and rank. -/
theorem pair_placed (sep : Apart d m pairWrites)
    (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : PairInput a d p n i entry.mem) (live : entry.halted = false) :
    ∃ z fuel, (Output xs s n i z.mem ∧ PairInput a d p n i z.mem) ∧
      ∀ P, At P entry.pc (fragment ctl (lowered pair) entry.pc) →
        ∀ L, entry.pc+68 ≤ L → Execution (pairWindow a d p n i) pair pairWrites
          P entry z fuel (visitsCost xs s n i) L := by
  apply placed pair_checked _ _ (pair_intrinsic sep hx hs h) live
  · rw [pair_size]
    change 68 ≤ cells d m
    unfold cells
    omega
  · intro r hit
    rw [mem_pair] at hit
    omega

/-- Each input word, including R and both descriptors, is unchanged
throughout the placed call, so other outer-loop slots can be retained. -/
theorem pair_preserved {P : Program} {z : State} {fuel ticks L j : ℕ}
    (e : Execution W pair pairWrites P entry z fuel ticks L)
    (sep : Apart d m pairWrites) (h : PairInput a d p n i entry.mem)
    (hj : j ≤ fuel) {v : State} (hv : v ∈ (run P j entry).support) :
    PairInput a d p n i v.mem ∧
      ∀ r, 38 ≤ r → r ≠ 256 → v.mem r = entry.mem r := by
  have f := e.preserved hj hv
  exact ⟨h.frame sep f, fun r _ _ => f r (by rw [mem_pair]; omega)⟩

/-- A caller can supply a new R and retain the rest of its frame. No
requirement is made on the values at the previous output locations. -/
theorem PairInput.reenter {j : ℕ} (h : PairInput a d p n i u)
    (sep : Apart d m (insert 207 pairWrites))
    (f : SameOutside (insert 207 pairWrites) u v)
    (next : v 207 = (power n j : ℤ)) : PairInput a d p n j v := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun r => (f _ (sep.num r)).trans (h.num r),
    fun r => (f _ (sep.den r)).trans (h.den r)⟩, ?_, ?_, next, ?_, ?_⟩
  all_goals
    refine (f _ (by decide)).trans ?_
    first | exact h.nb | exact h.ns | exact h.db | exact h.ds | exact h.len |
      exact h.rank | exact h.dyadic | exact h.vn | exact h.vd

#print axioms scanWindow
#print axioms pairWindow
#print axioms scan_intrinsic
#print axioms pair_intrinsic
#print axioms scan_placed
#print axioms pair_placed
#print axioms pair_preserved
#print axioms PairInput.reenter

end CVPRelease.PickScan
