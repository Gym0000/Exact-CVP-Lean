import ExactCVP.ReleaseLayerCachePlaced

/-! # Physical breakpoints and stores on the same host execution -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}
variable {P : Program} {s z : State}
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

open LinftySVP.Algorithm (run_add)

def afterCut (m n k : ℕ) :=
  6 + (5 + (ColumnRAM.gatherTicks (m*(n-k)) 7 + ColumnRAM.gatherTicks m 3)) + 21

/-- At PC + 7 the visit register contains k. At PC + 93 the real return
register holds the multiplier. The remaining prefix returns to PC + 153. -/
theorem Preparation.cut (x : Preparation P s z F X y D k) (l : Layout g F m n)
    (h : Input g F X y D k s.mem) (rep : Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    let W := inputWindow F X y D k
    ∃ a b, run P 7 s = PMF.pure a ∧ a.pc = s.pc+7 ∧
      CutGram.CutInput F g X y k a.mem ∧ At P a.pc (CutGram.cutProgram a.pc) ∧
      CutGram.Execution W P a b F g (ScaledWeights.basisBits X y) X y k ∧
      run P (7 + CutGram.ticks m n k) s = PMF.pure b ∧ b.pc = s.pc+93 ∧
      b.mem 214 = (GramCore.run X y k).denom ∧
      z.mem 181 = b.mem 214 * s.mem 163 ∧
      run P (afterCut m n k) b = PMF.pure z := by
  intro W
  have room : Room W F m n k := l.room k _ _
  have wide : 3 * GramActual.field m n (ScaledWeights.basisBits X y) ≤ W.width := by
    change _ ≤ width m n (ScaledWeights.basisBits X y) (bits D)
    unfold width
    omega
  have hd : bits D ≤ W.width := by
    change _ ≤ width m n (ScaledWeights.basisBits X y) (bits D)
    unfold width
    omega
  obtain ⟨_,load,input,_⟩ := load_exact l room h hk hd
  have site : At P s.pc (prepareProgram s.pc) := x.paid.atPC
  obtain ⟨a,first⟩ := CacheRAM.charge load input (len := 7) rfl x.paid.start site.first.first
  have atCut : At P a.pc (CutGram.cutProgram a.pc) := by
    rw [first.next]
    exact site.first.second.first
  obtain ⟨_,_,b,cut⟩ := CutGram.program (room.gram l) first.result hk (rep.independent full)
    (ScaledWeights.basis_small X y) wide first.live atCut
  have path : run P (7 + CutGram.ticks m n k) s = PMF.pure b := by
    rw [run_add,first.deterministic,PMF.pure_bind,cut.law]
  have product := cut.placed.result.final.denom
  refine ⟨a,b,first.deterministic,first.next,first.result,atCut,cut,path,?_,product,?_,?_⟩
  · rw [cut.pc, first.next, Nat.add_assoc]
  · rw [x.ready.ports.den,product,h.den]; rfl
  · have law := x.paid.returned
    rw [show prepareTicks m n k = 7 + CutGram.ticks m n k + afterCut m n k by
      unfold prepareTicks projectTicks afterCut
      omega, run_add, path, PMF.pure_bind] at law
    exact law

/-- The last 163 instructions run on the actual return state of preparation.
The access log after the second Gram pass starts in the same host, and
every allocated cache cell receives a physical store. -/
structure Construction (P : Program) (b z : State) (F : ℕ)
    (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) : Prop where
  site : At P b.pc (CacheRAM.fullProgram b.pc)
  paid : CacheRAM.Charged (inputWindow F X y D k) P b z CacheRAM.fullText 163
    (CacheRAM.fullTicks m (n-k))
    (CacheRAM.fullWrites (pivots F m n k) (cacheBase F m n k) m (n-k))
    (Complete F X y D k)
  trace : ∃ r, run P (CacheRAM.prepareTicks m (n-k)) b = PMF.pure r ∧
    r.pc = b.pc + 94 ∧ run P (CacheRAM.ticks m (n-k)) r = PMF.pure z ∧
    Chunks.Follows P r (CacheRAM.accessLog (pivots F m n k) (source F m k)
      (cacheBase F m n k) (scale X y D k) (columns X y k) (rhs X y k)
      (GramCore.run (columns X y k) (rhs X y k) (n-k)))
  stores : CacheRAM.Stores P b (CacheRAM.fullTicks m (n-k)) (cacheBase F m n k) (n-k) z.mem

theorem Execution.split (x : Execution P s z F X y D k) (l : Layout g F m n)
    (h : Input g F X y D k s.mem) (rep : Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    ∃ b, Preparation P s b F X y D k ∧ Construction P b z F X y D k ∧
      CacheRAM.Stores P s (ticks m n k) (cacheBase F m n k) (n-k) z.mem := by
  have site : At P s.pc (program s.pc) := x.paid.atPC
  obtain ⟨b,pre⟩ := prepare_placed l h rep full hk x.paid.start site.first
  have here : At P b.pc (CacheRAM.fullProgram b.pc) := by
    rw [pre.paid.pc]
    exact site.second
  let w := ScaledWeights.basisBits X y
  have room := l.room k w (bits D)
  obtain ⟨lay,sep⟩ := room.cache hk
  obtain ⟨p,li⟩ := suffix rep full hk
  obtain ⟨sm,den⟩ := sizes (rep.independent full) (ScaledWeights.basis_small X y) (le_refl (bits D)) k
  have hd : bits (scale X y D k) ≤ (inputWindow F X y D k).width := by
    refine den.trans ?_
    change _ ≤ width m n (ScaledWeights.basisBits X y) (bits D)
    unfold width
    omega
  have wide : width m n w (bits D) ≤ (inputWindow F X y D k).width := le_rfl
  obtain ⟨r,c,first,last,log,done,stores⟩ := CacheRAM.full_split lay sep pre.ready.initial
    (p.independent li) sm p.pos (hd.trans (ColumnRAM.env_width _)) (cache_wide k wide)
    pre.paid.live here
  have same : c = z := by
    have law := x.paid.returned
    rw [ticks, run_add, pre.paid.returned, PMF.pure_bind, done.deterministic] at law
    have mem : c ∈ (PMF.pure c).support := by simp
    rwa [law, PMF.mem_support_pure_iff] at mem
  subst c
  refine ⟨b,pre,⟨here,done,⟨r,first.deterministic,first.next,last.deterministic,log⟩,stores⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,store⟩ := stores i hi
  exact ⟨prepareTicks m n k+j, Nat.add_lt_add_left hj _, by rw [pre.paid.resume]; exact store⟩

theorem Construction.during {b a : State} {i : ℕ} (x : Construction P b z F X y D k)
    (h : Ready F X y D k b.mem) (hf : 265 ≤ F) (hk : k ≤ n)
    (hi : i ≤ CacheRAM.fullTicks m (n-k)) (ha : a ∈ (run P i b).support) :
    Views F X y k a.mem ∧ Ports F m n k (scale X y D k) a.mem :=
  h.during hf hk (x.paid.caller i hi a ha).2

#print axioms Preparation.cut
#print axioms Execution.split
#print axioms Construction.during

end CVPRelease.LayerCache
