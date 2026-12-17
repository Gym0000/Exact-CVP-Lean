import ExactCVP.ReleaseTrialStockTables

/-! # Reusable stock across allocation and low scratch initialization -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open LinftySVP.Algorithm.Structured (SameOutside)

/-- Immutable data at the start of the chronological scan. F records the
original exclusive end. The history witness connects this memory to the
actual producer even when scratch has since been overwritten. -/
structure Stock (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (F : ℕ) (v : Memory) : Prop where
  main : Regime.main c n = true
  full : LinearIndependent ℚ A.col
  history : ∃ s, TrialTable.Ready c A t x us s ∧ F = atReg s.mem 212 ∧ Frame F s.mem v
  canonical : Canonical A t x v
  moves : Movement (replay A x n).basis c us v
  tables : Tables (replay A x n).basis c (atReg v 131) F v
  bound : F.size ≤ TrialTable.pointers c n (cvpBits A t).length

theorem of_frame (h : TrialTable.Ready c A t x us s) (main : Regime.main c n = true)
    (full : LinearIndependent ℚ A.col) (fr : Frame (atReg s.mem 212) s.mem v) :
    Stock c A t x us (atReg s.mem 212) v := by
  have canon := canonical h main full fr
  have moves := movement h fr canon.moveHigh
  have hi := moves.high.trans ((Nat.le_add_right ..).trans moves.room)
  refine ⟨main,full,⟨s,h,rfl,fr⟩,canon,moves,?_,h.bound⟩
  rw [fr.reg 131 (by decide)] at hi ⊢
  exact tables h.image fr hi

theorem recover (h : TrialTable.Ready c A t x us s) (main : Regime.main c n = true)
    (full : LinearIndependent ℚ A.col) : Stock c A t x us (atReg s.mem 212) s.mem :=
  of_frame h main full (Frame.refl ..)

theorem Stock.keep (h : Stock c A t x us F u) (fr : Frame F u v) : Stock c A t x us F v := by
  obtain ⟨s,r,rfl,g⟩ := h.history
  exact of_frame r h.main h.full (g.trans fr)

theorem Stock.after (h : Stock c A t x us F u) {writes : Finset ℕ}
    (fr : SameOutside writes u v)
    (safe : ∀ i ∈ writes, ¬ Live i ∧ (i < 265 ∨ F ≤ i)) : Stock c A t x us F v :=
  h.keep ⟨fun i hi => fr i (fun mem => (safe i mem).1 hi),
    fun i lo hi => fr i (fun mem => by have := (safe i mem).2; omega)⟩

/-- All occupied input blocks are inside [265,F). The inequalities also
cover empty width arrays whose bases can coincide. -/
structure Layout (m n F : ℕ) (v : Memory) : Prop where
  cols : 265 ≤ atReg v 244 ∧ atReg v 244 + (n*m+m) ≤ atReg v 245
  change : 265 ≤ atReg v 245 ∧ atReg v 245 + n*n ≤ atReg v 239
  wire : 265 ≤ atReg v 239 ∧ atReg v 239 + Input.fieldCount m n = atReg v 221
  matrix : 265 ≤ atReg v 221 ∧ atReg v 221 + m*n = atReg v 222
  target : 265 ≤ atReg v 222 ∧ atReg v 222 + m = atReg v 223
  zero : 265 ≤ atReg v 223 ∧ atReg v 223 + m = atReg v 224
  moves : 265 ≤ atReg v 224 ∧ atReg v 224 + atReg v 105*n ≤ atReg v 131
  short : 0 < atReg v 127 ∧ atReg v 127 ≤ atReg v 105 ∧
    atReg v 224 + atReg v 127*n ≤ atReg v 131
  lower : 265 ≤ atReg v 131 ∧ atReg v 131 + 2*atReg v 132 = atReg v 119
  upper : 265 ≤ atReg v 119 ∧ atReg v 119 + 2*atReg v 115 = atReg v 150
  descriptors : 265 ≤ atReg v 150 ∧ 0 < atReg v 151 ∧ atReg v 150 + 3*atReg v 151 = F

theorem Stock.layout (h : Stock c A t x us F v) : Layout m n F v := by
  have a := h.canonical.colsHigh
  have b := h.canonical.colsEnd
  have d := h.canonical.changeEnd
  obtain ⟨e,f,g,k⟩ := h.canonical.ends
  rw [Input.fields_length] at e
  obtain ⟨p,q,r,z,lt⟩ := h.tables.ends
  constructor
  · exact ⟨a,b⟩
  · exact ⟨by omega,d⟩
  · exact ⟨by omega,e⟩
  · exact ⟨by omega,f⟩
  · exact ⟨by omega,g⟩
  · exact ⟨by omega,k⟩
  · rw [atReg_eq h.moves.full]; exact ⟨h.moves.high,h.moves.room⟩
  · rw [atReg_eq h.moves.full]; exact ⟨h.moves.short.2.1,h.moves.short.2.2,h.moves.both.2.2.2.2⟩
  · exact ⟨p,q⟩
  · exact ⟨by omega,r⟩
  · exact ⟨by omega,by omega,z⟩

/-- Addresses used by all tables, including the base of either empty axis. -/
def Base (i : ℕ) : Prop :=
  i = 119 ∨ i = 131 ∨ i = 150 ∨ 221 ≤ i ∧ i ≤ 224 ∨ i = 239 ∨ i = 244 ∨ i = 245

theorem Layout.range (h : Layout m n F v) (i : ℕ) (hi : Base i) :
    265 ≤ atReg v i ∧ atReg v i < F := by
  obtain ⟨a,b,d,e,f,g,k,_,p,q,r⟩ := h
  rcases hi with rfl | rfl | rfl | hj | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · obtain ⟨_,_⟩ := hj
    interval_cases i <;> omega
  · omega
  · omega
  · omega

theorem Stock.ports (h : Stock c A t x us F v) {G : ℕ} (le : F ≤ G)
    (ptr : v 212 = (G:ℤ)) (clean : Guest.Clean G v) :
    NextTurn.Ports v G n (labels c n) := by
  have := h.layout.descriptors
  exact ⟨ptr,h.canonical.rank,h.moves.counters.tags,by omega,clean⟩

/-- Actual input at dispatch. The free pointer, live state and clean tail
come from the writer at this boundary. -/
structure Entry (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (s : State) : Prop where
  ready : TrialTable.Ready c A t x us s
  stock : Stock c A t x us (atReg s.mem 212) s.mem
  ports : NextTurn.Ports s.mem (atReg s.mem 212) n (labels c n)

theorem entry (h : TrialTable.Ready c A t x us s) (main : Regime.main c n = true)
    (full : LinearIndependent ℚ A.col) : Entry c A t x us s := by
  have st := recover h main full
  refine ⟨h,st,st.ports le_rfl ?_ h.clean⟩
  rw [atReg_eq h.image.out.next]
  exact h.image.out.next

#print axioms recover
#print axioms Stock.keep
#print axioms Stock.after
#print axioms Stock.layout
#print axioms Layout.range
#print axioms Stock.ports
#print axioms entry

end CVPRelease.TrialStock
