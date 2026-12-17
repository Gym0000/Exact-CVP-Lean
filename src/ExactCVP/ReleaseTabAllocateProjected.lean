import ExactCVP.ReleaseTabAllocateEntry

/-! The rebased scored table, starting from packed chronological trees. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open AppendRoots.Forest (Layout Tree Online roots finish touched envelope)
open AppendRoots (cursor)

variable {m n k n₀ : ℕ} {D : Bases} {P : Program} {a : State}
    {A : Basis m n} {t : Fin m → ℚ} {M : GramCore.Data m n} {v : GramCore.Column m}
    {e b q : ℤ} {prior : List (Coeff (n-k))} {ts : List (Tree (n-k))}

/-- Each tree may have its own quota and depth. Its observations come
from the packed online records, with all repetitions. There is a single
global minimum over the concatenation with the old controller prefix. -/
theorem projected_forest (gram : GramRebase.Represents M v e A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ n) (hq : 0 < q)
    (layout : Layout D.free D.raw prior ts)
    (ready : AppendRoots.Forest.Ready D.raw prior ts a.mem)
    (data : Retained D ⟨n₀, GramRebase.scale M v e k, b, q⟩ (GramRebase.projected M v k)
      (GramCore.run M v k).target a.mem)
    (apart : Apart D m (n-k) (cursor D.raw prior) (finish D.raw prior ts))
    (empty : ts = [] → a.mem 113 = (D.free : ℤ))
    {lists : List (List (Coeff (n-k)))} (online : List.Forall₂ Online ts lists)
    (live : a.halted = false) (code : At P a.pc (forestProgram a.pc)) :
    let c : Scalars := ⟨n₀, GramRebase.scale M v e k, b, q⟩
    let X := GramRebase.projected M v k
    let y := (GramCore.run M v k).target
    let U := Projector.image A k
    let T := RationalChart.projectOff A k t
    let xs := prior ++ lists.flatten
    let zs := select (score U T) (margin n₀ ((b : ℚ)/q)) xs
    let F := forestFree D.free ts
    ∃ d z i j, AppendRoots.Forest.Execution P D.raw prior ts a d i ∧
      Linked AppendRoots.Forest.loop (envelope ts prior.length) (touched D.raw ts prior.length)
        P (forestBases D ts) c X y U T ((b : ℚ)/q) xs a d z i j ∧
      d.mem 117 = (xs.length : ℤ) ∧ AppendRoots.readback (n-k) d.mem = xs ∧
      z.mem 41 = (zs.length : ℤ) ∧ TrimRAM.readRows (n-k) z.mem = zs ∧
      z.mem 113 = (top F xs.length (n-k) : ℤ) ∧
      TableAt z.mem (output F xs.length (n-k)) zs.get ∧
      run P (i+j) a = PMF.pure z ∧ z.pc = a.pc+1454 ∧ z.halted = false ∧
      DenomRAM.Billed P a z (i+j) ∧
      z.time ≤ a.time + (AppendRoots.Forest.time ts prior.length a.pc +
        timeBound F (a.pc+993) m (n-k) xs.length (dataWidth c X y xs)) := by
  have rep := TabSelect.of_cut gram full hk n₀ b q hq
  obtain ⟨d, z, i, j, forest, both, _, _, law, pc, on, _, _, _, _, cost⟩ :=
    forest_placed layout ready data apart empty rep live code
  rw [AppendRoots.Forest.online_roots online] at both cost
  have ctrl := (forest.online online).1
  have out := both.select.value
  exact ⟨d, z, i, j, forest, both, ctrl.stored, ctrl.read, out.count, out.read, out.free,
    out.cells, law, pc, on, both.bill, cost⟩

/-- When the original array is the actual finite-tape front-end output,
the physical return has the list order of the executable reference. -/
theorem tape_placed {l j w R B : ℕ} {c : Scalars} {X : IntTable m l} {y : Fin m → ℤ}
    {A : Basis m l} {qSq : ℚ} {order : TableRows.Order l} {sample : Front.Bits B → Coeff l}
    {tape : TableRows.Tape l j w B R}
    (h : Below D m l (TableRows.raw order j w R sample tape).length)
    (input : Input D c X y (TableRows.raw order j w R sample tape) a.mem)
    (rep : Represents c X y A t qSq) (live : a.halted = false)
    (code : At P a.pc (program a.pc)) :
    let xs := TableRows.raw order j w R sample tape
    let zs := TableRows.rows A t qSq c.n₀ order j w R sample tape
    ∃ z i, Execution P D c X y A t qSq xs a z i ∧ TrimRAM.readRows l z.mem = zs ∧
      z.mem 41 = (zs.length : ℤ) ∧ WordsAt z.mem (output D.free xs.length l) (cw zs) ∧
      z.mem 113 = (top D.free xs.length l : ℤ) ∧
      top D.free xs.length l ≤ D.free + capacity (R * 2^(l+4*w)) l := by
  obtain ⟨z, i, e⟩ := placed h input rep live code
  refine ⟨z, i, e, e.value.result.rows, e.value.count,
    (PeelRAM.words_iff ..).mpr e.value.cells, e.value.free, ?_⟩
  rw [top_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (TableRows.raw_length ..)) _

#print axioms projected_forest
#print axioms tape_placed

end CVPRelease.TabAllocate
