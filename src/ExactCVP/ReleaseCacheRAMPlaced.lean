import ExactCVP.ReleaseCacheRAMFull

/-! # Live placement, real instruction prices and preservation in the caller -/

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

open LinftySVP.Algorithm (run WellFormed)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {P : Program} {z v : State} {t : Text} {steps len : ℕ} {E : Finset ℕ}
  {post : Memory → Prop}

/-- Exact execution plus the host's real prefix bounds. The price includes the
address of the last jump target even when code is placed above the data. -/
structure Charged (W : Window) (P : Program) (z v : State) (t : Text) (len steps : ℕ)
    (E : Finset ℕ) (post : Memory → Prop) : Prop extends Placed W P z v t steps E post where
  exactPath : ExactRun W t z.mem v.mem steps E
  size : (lowered t).size = len
  next : v.pc = z.pc + len
  deterministic : run P steps z = PMF.pure v
  bounds : PrefixBounds P z steps W.hi (W.env (z.pc+len)).width
  cost : v.time ≤ z.time + W.unit (z.pc+len)*steps
  peak : WellFormed z → v.peak ≤ z.peak + 2*(W.unit (z.pc+len)*steps)
  caller : ∀ j ≤ steps, ∀ r ∈ (run P j z).support, r.halted = false ∧ SameOutside E z.mem r.mem

theorem charge (path : ExactRun W t z.mem u steps E) (out : post u)
    (size : (lowered t).size = len) (live : z.halted = false) (here : At P z.pc (code t z.pc)) :
    ∃ v, Charged W P z v t len steps E post := by
  obtain ⟨v,mem,pc,running,spans⟩ := path.steps z rfl
  subst u
  have done : Placed W P z v t steps E post :=
    ⟨pc,running live,out,path.frame,path.writes P z rfl live here,spans P live here⟩
  have limit : z.pc+(lowered t).size ≤ z.pc+len := by rw [size]
  exact ⟨v,done,path,size,pc.trans (congrArg (z.pc + ·) size),done.run_eq,
    (done.span _ limit).prefix,done.time_bound limit,done.peak_bound limit,
    fun _ hj _ hr => ⟨done.live_at hj hr,done.frame_at hj hr⟩⟩

theorem Charged.prefixIn (h : Charged W P z v t len steps E post) :
    PrefixIn t z.mem steps E := h.exactPath.writes

theorem Charged.runs (h : Charged W P z v t len steps E post) :
    Runs W t z.mem steps E post := h.exactPath.runs h.result

theorem Charged.price (h : Charged W P z v t len steps E post) :
    let L := addressBits (max W.hi (z.pc+len))
    v.time ≤ z.time + (1 + 3*L + (W.width + L + 3)^2)*steps := h.cost

theorem cache_placed (lay : Layout W p q a m n) (input : Input p q a D X y S z.mem)
    (size : Size W w D X y S) (live : z.halted = false) (here : At P z.pc (program z.pc)) :
    ∃ v, Charged W P z v text 69 (ticks m n) (writes a n) (Built p q a D X y S) ∧
      ∀ j ≤ ticks m n, ∀ r ∈ (run P j z).support,
        Packed r.mem q X y ∧ Packed r.mem p S.cols S.target ∧ r.mem 231 = D := by
  obtain ⟨_,path,out⟩ := cache_exact lay input size
  obtain ⟨v,done⟩ := charge path out text_size live here
  refine ⟨v,done,?_⟩
  intro j hj r hr
  have fr := (done.caller j hj r hr).2
  have low := lay.low
  exact ⟨packed_keep input.xs lay.qLow lay.originals fr,packed_keep input.ys lay.pLow lay.pivots fr,
    (fr 231 (by rw [writes,Finset.mem_union,mem_bank,mem_rg]; omega)).trans input.den⟩

theorem placed (lay : Layout W p q a m n) (input : Input p q a D X y (GramCore.run X y n) z.mem)
    (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 2*GramActual.field m n w ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (program z.pc)) :
    ∃ v, Charged W P z v text 69 (ticks m n) (writes a n)
      (Built p q a D X y (GramCore.run X y n)) ∧
      ∀ j ≤ ticks m n, ∀ r ∈ (run P j z).support,
        Packed r.mem q X y ∧ Packed r.mem p (GramCore.run X y n).cols
          (GramCore.run X y n).target ∧ r.mem 231 = D :=
  cache_placed lay input (uniform ind small pos den wide) live here

theorem full_source (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y s) (fr : SameOutside (fullWrites p a m n) s u) :
    Packed u q X y ∧ u 230 = (a : ℤ) ∧ u 231 = D := by
  have hp := lay.pLow
  have hq := lay.qLow
  have low := lay.low
  have held : ∀ r : ℕ, r = 230 ∨ r = 231 → u r = s r := by
    intro r _
    apply fr
    simp only [fullWrites,prepareWrites,savedRegs,GramRAM.fullWrites,GramRAM.stageWrites,
      restoredRegs,writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,
      GramRAM.mem_stageLocal,mem_bank]
    omega
  refine ⟨?_,(held 230 (.inl rfl)).trans h.dest,(held 231 (.inr rfl)).trans h.den⟩
  intro j hj l
  have addr : q+j*m+l.val ∈ rg q ((n+1)*m) := Edge.row_mem q (⟨j,by omega⟩ : Fin (n+1)) l
  have free := Finset.disjoint_left.mp sep addr
  have free' := Finset.disjoint_left.mp lay.originals addr
  rw [mem_rg] at free free'
  refine (fr _ ?_).trans (h.xs j hj l)
  simp only [fullWrites,prepareWrites,savedRegs,GramRAM.fullWrites,GramRAM.stageWrites,
    restoredRegs,writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,
    GramRAM.mem_stageLocal,mem_bank]
  omega

theorem full_placed (lay : Layout W p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (h : Initial p q a D X y z.mem) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ (W.env 0).width)
    (wide : 3*GramActual.field m n w ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (fullProgram z.pc)) :
    ∃ v, Charged W P z v fullText 163 (fullTicks m n) (fullWrites p a m n)
      (Complete p q a D X y) ∧
      ∀ j ≤ fullTicks m n, ∀ r ∈ (run P j z).support,
        Packed r.mem q X y ∧ r.mem 230 = (a : ℤ) ∧ r.mem 231 = D := by
  obtain ⟨_,path,out⟩ := full_exact lay sep h ind small pos den wide
  obtain ⟨v,done⟩ := charge path out full_size live here
  exact ⟨v,done,fun j hj r hr => full_source lay sep h (done.caller j hj r hr).2⟩

#print axioms charge
#print axioms Charged.price
#print axioms cache_placed
#print axioms placed
#print axioms full_placed
end CVPRelease.CacheRAM
