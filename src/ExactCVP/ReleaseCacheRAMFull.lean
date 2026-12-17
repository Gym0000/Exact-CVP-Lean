import ExactCVP.ReleaseCacheRAMBridge

/-! # From the original packed columns alone to the complete cache -/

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

def prepareText : Text :=
  .seq (block preserveOps) (.seq GramRAM.fullText (block restoreOps))
def fullText : Text := .seq prepareText text
def fullProgram := code fullText

def prepareTicks (m n : ℕ) := 5 + (GramRAM.fullTicks m n + 4)
def fullTicks (m n : ℕ) := prepareTicks m n + ticks m n

def prepareWrites (p m n : ℕ) :=
  savedRegs ∪ (GramRAM.fullWrites p m n ∪ restoredRegs)
def fullWrites (p a m n : ℕ) := prepareWrites p m n ∪ writes a n

theorem prepare_size : (lowered prepareText).size = 94 := rfl
theorem full_size : (lowered fullText).size = 163 := rfl
theorem full_length (pc : ℕ) : (fullProgram pc).length = 163 := GramRAM.code_length ..
theorem full_clean : coinFree (lowered fullText) = true := rfl

theorem full_rate (m n : ℕ) :
    2 * fullTicks m n =
      16*((n+1)*m) + n*(n+1)*(23*m+17) + 2*n*(10*m+24) +
      2*(n*n*(10*m+13) + n*(10*m+25)) + 66 := by
  rw [fullTicks,prepareTicks,rate,Nat.mul_add,Nat.mul_add,Nat.mul_add,GramRAM.full_rate]
  ring

theorem Layout.gram (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m))) :
    GramLayout W p q m n :=
  ⟨lay.pLow,lay.qLow,lay.pEnd,lay.qEnd,lay.count,sep⟩

/-- The state after the first 94 instructions satisfies the entire cache ABI. -/
theorem prepare_exact (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (small : Small w X y) (spare : w ≤ (W.env 0).width)
    (stages : GramRAM.AtCuts W X y) :
    ∃ u, ExactRun W prepareText s u (prepareTicks m n) (prepareWrites p m n) ∧
      Input p q a D X y (GramCore.run X y n) u ∧ u 214 = (GramCore.run X y n).denom := by
  obtain ⟨v,start,input,saved⟩ := preserve_exact lay h
  obtain ⟨z,gram,done⟩ := gram_exact (lay.gram sep) input small spare stages
  obtain ⟨u,last,ready⟩ := restore_exact (S := GramCore.run X y n) lay
    (saved.afterGram lay.pLow gram.frame) done.xs done.ys
  have sub₁ : savedRegs ⊆ prepareWrites p m n := Finset.subset_union_left
  have sub₂ : GramRAM.fullWrites p m n ⊆ prepareWrites p m n :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have sub₃ : restoredRegs ⊆ prepareWrites p m n :=
    Finset.subset_union_right.trans Finset.subset_union_right
  exact ⟨u,(start.enlarge sub₁).seq ((gram.enlarge sub₂).seq (last.enlarge sub₃)),
    ready,(last.frame 214 (by decide)).trans done.denom⟩

/-- Two independent readings of the last scale. One is returned by Gram and one
is carried by the diagonal scan. -/
structure Complete (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (u : Memory) : Prop
    extends Built p q a D X y (GramCore.run X y n) u where
  gramDen : u 214 = (GramCore.run X y n).denom
  agree : u 38 = u 214

/-- Also usable with direct per-cut estimates in degenerate dimensions. -/
theorem full_of_cuts {b : ℕ} (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (small : Small w X y) (spare : w ≤ (W.env 0).width)
    (stages : GramRAM.AtCuts W X y) (size : Size W b D X y (GramCore.run X y n)) :
    ∃ u, ExactRun W fullText s u (fullTicks m n) (fullWrites p a m n) ∧
      Complete p q a D X y u := by
  obtain ⟨v,first,ready,det⟩ := prepare_exact lay sep h small spare stages
  obtain ⟨u,second,built⟩ := cache_exact lay ready size
  have low := lay.low
  have final := (second.frame 214 (by rw [writes,Finset.mem_union,mem_bank,mem_rg]; omega)).trans det
  exact ⟨u,(first.enlarge Finset.subset_union_left).seq (second.enlarge Finset.subset_union_right),
    built,final,(built.finalScale.trans (scale_at_cut X y le_rfl)).trans final.symm⟩

theorem full_exact (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width) :
    ∃ u, ExactRun W fullText s u (fullTicks m n) (fullWrites p a m n) ∧
      Complete p q a D X y u := by
  have spare : w ≤ (W.env 0).width := by
    rw [GramActual.field_eq] at wide
    simp only [Window.env]
    omega
  exact full_of_cuts lay sep h small spare (GramActual.stages ind small wide)
    (uniform ind small pos den (by omega))

theorem full_runs (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width) :
    Runs W fullText s (fullTicks m n) (fullWrites p a m n) (Complete p q a D X y) := by
  obtain ⟨_,path,post⟩ := full_exact lay sep h ind small pos den wide
  exact path.runs post

#print axioms prepareText
#print axioms fullText
#print axioms fullProgram
#print axioms fullTicks
#print axioms full_rate
#print axioms full_of_cuts
#print axioms full_exact
#print axioms full_runs
end CVPRelease.CacheRAM
