import ExactCVP.ReleaseParityKeysCost

/-! # Entry memory, with width measured on just the two source tables -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open LinftySVP.Algorithm renaming space → ramSpace

variable {W : Window} {B : Bases} {n p u w : ℕ} {s : Mem}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}

/-- A proof-side measurement. No pass to find this maximum is in the text.
In particular this excludes the old values in every writable array. -/
noncomputable def dataWidth (s : Mem) (p : ℕ) (B : Bases) (u n : ℕ) :=
  (rg p (u*n) ∪ rg B.scores u).sup fun a => bitCount (s a)

theorem Input.widths (h : Input p B xs score s) (bound : dataWidth s p B xs.length n ≤ w) :
    FitsTable w xs.get ∧ Fits w score := by
  constructor
  · intro i j
    rw [← h.coeff i j]
    exact (Finset.le_sup (f := fun a => bitCount (s a))
      (Finset.mem_union_left _ (Edge.row_mem p i j))).trans bound
  · intro i
    rw [← h.scores i]
    exact (Finset.le_sup (f := fun a => bitCount (s a))
      (Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩))).trans
      bound

/-- Recover the logical occurrence list without any distinctness assumption. -/
def rowsAt (s : Mem) (p u n : ℕ) : List (Spec.Coeff n) :=
  List.ofFn (Edge.tableView s p u n)

theorem rowsAt_length (s : Mem) (p u n : ℕ) : (rowsAt s p u n).length = u :=
  List.length_ofFn

theorem rowsAt_table (s : Mem) (p u n : ℕ) : TableAt s p (rowsAt s p u n).get := by
  intro i j
  rw [List.get_eq_getElem]
  unfold rowsAt
  rw [List.getElem_ofFn]
  rfl

theorem rowsAt_eq (h : TableAt s p xs.get) : rowsAt s p xs.length n = xs := by
  have eq : Edge.tableView s p xs.length n = xs.get := funext fun i => funext fun j => h i j
  rw [rowsAt, eq, List.ofFn_get]

/-- Raw two-source contract. The keys, winner order, score values and
occurrence list in the postcondition all come from the entry memory. -/
theorem from_memory (lay : Layout W p B u n) (args : WinnerRAM.Args s B u)
    (dim : s 202 = (n : ℤ)) (base : s 217 = (p : ℤ)) (bound : dataWidth s p B u n ≤ W.width) :
    let ys := rowsAt s p u n
    let sc := WinnerRAM.scoresAt s B ys.length
    Runs W text s (ticks u n) (writes B ys sc) (Result s p B ys sc) := by
  let ys := rowsAt s p u n
  have len : ys.length = u := rowsAt_length ..
  have input : Input p B ys (WinnerRAM.scoresAt s B ys.length) s :=
    ⟨by rwa [len], dim, base, rowsAt_table s p u n, fun _ => rfl⟩
  obtain ⟨hx, hs⟩ := input.widths (w := W.width) (by rwa [len])
  have layout : Layout W p B ys.length n := by rwa [len]
  have path := run layout input hx hs
  rw [show ticks ys.length n = ticks u n by rw [len]] at path
  exact path

/-- Gapless layout, including the actual data width and placement widths.
Here the only data assumption is the resident descriptor and the two input
tables. The score identity is part of the input specification. -/
theorem adjacent_clean {m : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}
    {P : Prog} {a : CPU} (high : 256 < p)
    (h : Input p (adjacent p xs.length n) xs (WinnerClient.score A t xs) a.mem)
    (live : a.halted = false) (code : AtPC P a.pc (program a.pc)) :
    let B := adjacent p xs.length n
    let w := dataWidth a.mem p B xs.length n
    let d := addressBudget p xs.length n (a.pc+109)
    ∃ z k, Placed (window p xs.length n w) p B xs (WinnerClient.score A t xs)
        (a.pc+109) P a z k ∧
      Selected a.mem p B A t xs z.mem ∧
      z.time ≤ a.time + timeBound xs.length n w d ∧
      z.peak ≤ max a.peak (ramSpace a.mem + spaceBound xs.length w d) := by
  obtain ⟨hx, hs⟩ := h.widths le_rfl
  obtain ⟨z, k, path, budget⟩ := adjacent_placed high h hx hs live code
  exact ⟨z, k, path, path.result.selected, budget⟩

#print axioms rowsAt_length
#print axioms rowsAt_table
#print axioms Input.widths
#print axioms rowsAt_eq
#print axioms from_memory
#print axioms adjacent_clean

end CVPRelease.ParityKeys
