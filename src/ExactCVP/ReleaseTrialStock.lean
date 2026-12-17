import ExactCVP.ReleaseTrialStockBoundary

/-!
# Trial stock on the original CVP input

* `entry` and `recover` use only the actual ready state, the main guard
  and independent columns. The canonical payload is recovered through
  `source`, including the two passes between the stream and the filters.
* `Stock.canonical` exposes the two denominators, transformation, fields
  and cleared score data. `Stock.rows` gives both lengths at one base.
  `Stock.tables` provides the ordered arrays, physical descriptors and
  `NextTurn.Table`. `Stock.layout` bounds the occupied intervals.
* `release` gives one rate-zero width for all live inputs on all paths.
  `all_histories` also supplies the supported-history bounds and the
  physical coefficient widths of both movement tables.
* `Stock.keep` and `History.allocate` retain the original exclusive end
  while the current frontier advances. The caller may overwrite all
  excluded low scratch. `Stock.winner` needs the actual four header writes.
* `placed` and `dispatch` connect the fixed programs at arbitrary sites.
  No additional instructions or cache are installed here.
-/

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

open LinftySVP.Algorithm (bits)
open TurnTable (read encode requests)
variable {S : Program} {U : Cost}

/-- Register 150 really was the preceding frontier. The three-word
sequence fills the entire interval up to the signed pointer in 212. -/
theorem Entry.descriptors (h : Entry c A t x us s) :
    let v := s.mem
    let d := atReg v 150
    let k := atReg v 151
    let rs := requests (atReg v 131) (atReg v 132) (atReg v 119) (atReg v 115) (atReg v 125)
    (∃ p, Positions.Ready c A t x us p ∧ s.pc = p.pc+57 ∧ v 150 = p.mem 212 ∧
      LinftySVP.Algorithm.Structured.SameOutside (TurnTable.writes d k) p.mem v) ∧
    WordsAt v d (encode rs) ∧ read v = rs ∧ k = rs.length ∧
    v 212 = ((d+3*k:ℕ):ℤ) ∧ 0 < k ∧
    ∀ i < k, 265 ≤ d+3*i ∧ d+3*i+2 < atReg v 212 ∧
      TrialTable.Valid v i (TrialTable.slot v i) := by
  obtain ⟨p,prev,pc,base,frame,_⟩ := h.ready.previous
  obtain ⟨words,readback,num,_⟩ := h.ready.image.stored
  obtain ⟨_,pos,stop⟩ := h.stock.layout.descriptors
  rw [← base] at frame
  refine ⟨⟨p,prev,pc,base,frame⟩,words,readback,num,?_,pos,?_⟩
  · rw [stop]
    exact h.ports.free
  · intro i lt
    have loc := h.stock.tables.signed lt
    exact ⟨loc.1,loc.2.1,h.ready.image.valid lt⟩

/-- On every supported tape and shared movement sample, the same memory
carries the original-input estimates and the actual chronological law. -/
theorem all_histories (h : TrialTable.Ready c A t x us s) (main : Regime.main c n = true)
    (full : LinearIndependent ℚ A.col)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S U) c 4).support) :
    Entry c A t x us s ∧ History c A t x us S U (atReg s.mem 212) s.mem :=
  let e := entry h main full
  ⟨e,e.stock.supported hx hu⟩

/-- Uniform chronological trial interface. The bound is a function of
the original rank and bit length only. The structural and live word
conclusions also hold without either support hypothesis. -/
theorem release : HasRate width 0 ∧
    ∀ {m n : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
      {us : List (Coeff n)} {s : State},
    TrialTable.Ready c A t x us s → Regime.main c n = true → LinearIndependent ℚ A.col →
    let B := (replay A x n).basis
    let w := width n (cvpBits A t).length
    let v := s.mem
    let F := atReg v 212
    Entry c A t x us s ∧ Layout m n F v ∧ Widths m n F w v ∧ bits (v 212) ≤ w ∧
    NextTurn.Table v (atReg v 131) (coldPairs B c) (atReg v 119) (hotPairs B c)
      (atReg v 125) (atReg v 150) (read v) ∧
    atReg v 150 + 3*(read v).length = F ∧
    (∀ search, TrialTable.actions B t v search = GridOrder.turns B t c us search) ∧
    (∀ {u}, Frame F v u → Stock c A t x us F u ∧ Widths m n F w u) ∧
    ∀ {S : Program} {U : Cost}, x ∈ (Greedy.history A (Driver.rounds n) S U n).support →
      Sampled B c S U us → History c A t x us S U F v := by
  refine ⟨width_rate,?_⟩
  intro m n c A t x us s h main full B w v F
  have e := entry h main full
  have st := e.stock
  obtain ⟨tab,_,top⟩ := st.tables.physical
  refine ⟨e,st.layout,st.widths,?_,tab,top,st.actions,
    fun fr => ⟨st.keep fr,(st.keep fr).widths⟩,fun hx hu => st.supported hx hu⟩
  change bits (s.mem 212) ≤ _
  rw [e.ports.free]
  exact st.frontier

#print axioms TrialTable.text
#print axioms TrialTable.program
#print axioms NextTurn.code
#print axioms TurnWinner.text
#print axioms TurnWinner.code
#print axioms width
#print axioms Entry.descriptors
#print axioms all_histories
#print axioms release

end CVPRelease.TrialStock
