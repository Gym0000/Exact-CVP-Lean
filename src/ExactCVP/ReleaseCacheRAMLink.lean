import ExactCVP.ReleaseCacheRAMHandoff

/-! # A single image from the original packed input through the shear ABI -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

variable {T : ZM n n} {b dst : ℕ} {P : Program} {z : State}

theorem Resident.afterCache (h : Resident W b dst k T s)
    (lay : Layout W p q a m n) (sep : Disjoint (rg a (cells n)) (rg b (n*n)))
    (fr : SameOutside (writes a n) s u) : Resident W b dst k T u := by
  have low := lay.low
  have high := h.high
  apply h.keep fr
  · apply Finset.disjoint_left.mpr
    intro l hl hr
    rw [writes,Finset.mem_union,mem_bank] at hl
    have := mem_rg.mp hr
    exact Finset.disjoint_left.mp sep (hl.resolve_left (by omega)) hr
  · intro l _ _
    rw [writes,Finset.mem_union,mem_bank,mem_rg]
    omega

theorem Resident.afterFull (h : Resident W b dst k T s) (lay : Layout W p q a m n)
    (out : Disjoint (rg a (cells n)) (rg b (n*n)))
    (work : Disjoint (rg p ((n+1)*m)) (rg b (n*n)))
    (fr : SameOutside (fullWrites p a m n) s u) : Resident W b dst k T u := by
  have low := lay.low
  have hp := lay.pLow
  have high := h.high
  apply h.keep fr
  · apply Finset.disjoint_left.mpr
    intro l hl hr
    have away := Finset.disjoint_right.mp out hr
    have away' := Finset.disjoint_right.mp work hr
    rw [mem_rg] at hr away away'
    simp only [fullWrites,prepareWrites,savedRegs,GramRAM.fullWrites,GramRAM.stageWrites,
      restoredRegs,writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,
      GramRAM.mem_stageLocal,mem_bank] at hl
    omega
  · intro l _ _
    simp only [fullWrites,prepareWrites,savedRegs,GramRAM.fullWrites,GramRAM.stageWrites,
      restoredRegs,writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,
      GramRAM.mem_stageLocal,mem_bank]
    omega

def toBatchText : Text := .seq text (block handoffOps)
def linkedText : Text := .seq fullText (block handoffOps)
def linkedProgram := code linkedText
def linkedTicks (m n : ℕ) := fullTicks m n + 8
def linkedWrites (p a m n : ℕ) := fullWrites p a m n ∪ handoffWrites

theorem toBatch_size : (lowered toBatchText).size = 77 := rfl
theorem linked_size : (lowered linkedText).size = 171 := rfl
theorem linked_length (pc : ℕ) : (linkedProgram pc).length = 171 := GramRAM.code_length ..
theorem linked_clean : coinFree (lowered linkedText) = true := rfl

theorem toBatch_exact (lay : Layout W p q a m n) (input : Input p q a D X y S s)
    (size : Size W w D X y S) (extra : Resident W b dst k T s)
    (out : Disjoint (rg a (cells n)) (rg b (n*n))) (hk : k ≤ n) :
    ∃ u, ExactRun W toBatchText s u (ticks m n + 8) (writes a n ∪ handoffWrites) ∧
      Ready p q a b dst D X y S T hk u := by
  obtain ⟨v,first,done⟩ := cache_exact lay input size
  obtain ⟨u,last,post⟩ := handoff_exact lay done (extra.afterCache lay out first.frame) hk
  exact ⟨u,(first.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right),post⟩

theorem linked_exact (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (extra : Resident W b dst k T s) (out : Disjoint (rg a (cells n)) (rg b (n*n)))
    (work : Disjoint (rg p ((n+1)*m)) (rg b (n*n))) (hk : k ≤ n) :
    ∃ u, ExactRun W linkedText s u (linkedTicks m n) (linkedWrites p a m n) ∧
      Ready p q a b dst D X y (GramCore.run X y n) T hk u := by
  obtain ⟨v,first,done⟩ := full_exact lay sep h ind small pos den wide
  obtain ⟨u,last,post⟩ := handoff_exact lay done.toBuilt
    (extra.afterFull lay out work first.frame) hk
  exact ⟨u,(first.enlarge Finset.subset_union_left).seq (last.enlarge Finset.subset_union_right),post⟩

theorem linked_runs (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (extra : Resident W b dst k T s) (out : Disjoint (rg a (cells n)) (rg b (n*n)))
    (work : Disjoint (rg p ((n+1)*m)) (rg b (n*n))) (hk : k ≤ n) :
    Runs W linkedText s (linkedTicks m n) (linkedWrites p a m n)
      (Ready p q a b dst D X y (GramCore.run X y n) T hk) := by
  obtain ⟨_,path,post⟩ := linked_exact lay sep h ind small pos den wide extra out work hk
  exact path.runs post

theorem linked_placed (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y z.mem) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (extra : Resident W b dst k T z.mem) (out : Disjoint (rg a (cells n)) (rg b (n*n)))
    (work : Disjoint (rg p ((n+1)*m)) (rg b (n*n))) (hk : k ≤ n)
    (live : z.halted = false) (here : At P z.pc (linkedProgram z.pc)) :
    ∃ v, Charged W P z v linkedText 171 (linkedTicks m n) (linkedWrites p a m n)
      (Ready p q a b dst D X y (GramCore.run X y n) T hk) := by
  obtain ⟨_,path,post⟩ := linked_exact lay sep h ind small pos den wide extra out work hk
  exact charge path post linked_size live here

#print axioms toBatchText
#print axioms linkedText
#print axioms linkedProgram
#print axioms linkedTicks
#print axioms toBatch_exact
#print axioms linked_exact
#print axioms linked_runs
#print axioms linked_placed
end CVPRelease.CacheRAM
