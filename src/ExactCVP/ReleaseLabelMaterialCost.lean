import ExactCVP.ReleaseLabelMaterialRun

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}
  {C : Twice.Cleared m n}

variable {P : Program} {t : State} {H L : ℕ}

/-- A sufficient window with no hidden dependence on caller payload widths. -/
def window (H u n w : ℕ) : Window := ⟨258,H,width u n w,by decide⟩

def bitCost (H L u r m n w : ℕ) :=
  let a := (max H L).size
  (1+3*a+(width u n w+a+3)^2) * (10+r*(m*(20*n+42)+21*n+61))

theorem cost_eq (H L u r m n w : ℕ) :
    (window H u n w).unit L * ticks r m n = bitCost H L u r m n w := by
  rw [MatVec.price_eq, (rate r m n).1]
  rfl

theorem material_bit_cost (l : Layout (window H u n w) b u r m n) (d : Entry b C A h ids t.mem)
    (a : Bounds w C A h) (live : t.halted = false)
    (code : At P t.pc (materialProgram t.pc)) (limit : t.pc+146 ≤ L) :
    ∃ v, Returned (window H u n w) L P t v 146 (ticks r m n) (writes b r m n) ∧
      Result b C A h ids v.mem ∧ v.time ≤ t.time + bitCost H L u r m n w ∧
      ∀ k ≤ ticks r m n, ∀ y ∈ (run P k t).support, Entry b C A h ids y.mem := by
  obtain ⟨v, ret, res, pre⟩ := material_placed l d a le_rfl live code limit
  exact ⟨v, ret, res, by rw [← cost_eq]; exact ret.time, pre⟩

theorem result_bits (a : Bounds w C A h) (ids : Pairs r u) :
    FitsTable (MatVec.sumWidth (w+2) n + 1) (mids C A h ids) ∧
    FitsTable (MatVec.sumWidth (w+2) n) (deltas C A ids) := by
  obtain ⟨hc, hp, hq, ht⟩ := a.extended ids
  refine ⟨?_, fun i => image_fits hc (hq i)⟩
  intro i j
  have dbl := bits_add_bound (C.first j) (C.first j) (L := bits (C.first j)) le_rfl le_rfl
  have ht' : bits (2*C.first j) ≤ MatVec.sumWidth (w+2) n := by
    rw [two_mul]
    exact dbl.trans (ht j)
  exact bits_sub_bound _ _ (image_fits hc (hp i) j) ht'

/-- Exactly the 31 ordinary scratch locations plus compiler control 256. -/
def scratch := (outer ∪ gatherTemps) ∪ (outer ∪ productTemps)

theorem scratch_cells {j : ℕ} : j ∈ scratch ↔
    (20 ≤ j ∧ j < 30) ∨ j = 200 ∨ j = 202 ∨ j = 213 ∨ j = 214 ∨ j = 216 ∨
    (231 ≤ j ∧ j < 247) ∨ j = 256 := by
  simp only [scratch, Finset.mem_union, mem_gatherTemps, productTemps, mem_callTemps, mem_inner,
    outer, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem scratch_size : scratch.card = 32 := by decide

theorem writes_eq (b : Bases) (r m n : ℕ) :
    writes b r m n = scratch ∪ (gathered b r n ∪ products b r m) := by
  unfold writes gatherWrites productWrites scanWrites scratch
  ac_rfl

theorem duo_card {p q : ℕ} (d : Duo W p q n) : (both p q n).card = n+n := by
  rw [both, Finset.card_union_of_disjoint d.sep]
  simp [rg]

theorem writes_card (l : Layout W b u r m n) :
    (writes b r m n).card = 32+r*(2*n+1+2*m) := by
  have free : Disjoint scratch (gathered b r n ∪ products b r m) := by
    apply Finset.disjoint_left.mpr
    intro j hj e
    have high := (Finset.mem_union.mp e).elim (l.high _) l.images.above
    rw [scratch_cells] at hj
    omega
  rw [writes_eq, Finset.card_union_of_disjoint free, scratch_size,
    Finset.card_union_of_disjoint l.gatherProd, gathered,
    Finset.card_union_of_disjoint l.distinct, vectors, products, duo_card l.dest, duo_card l.images]
  have c : (rg b.label r).card = r := by simp [rg]
  rw [c]
  ring

#print axioms bitCost
#print axioms material_bit_cost
#print axioms writes_card
#print axioms result_bits

end CVPRelease.LabelMaterial
