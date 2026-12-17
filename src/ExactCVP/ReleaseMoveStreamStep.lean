import ExactCVP.ReleaseMoveStreamControl

/-! # A charged traversal step with the complete physical draw label -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}

/-- The tape and both kinds of local failure remain distinguishable even
when the last coordinate is an all-zero row. -/
abbrev Label (m n h : ℕ) :=
  NetTape.Tape n h × NetTape.Plan m n × Option (Coeff n) × Coeff n

def row (l : Label m n h) : Coeff n := l.2.2.2

noncomputable def trial (S : Program) (τ : Cost) (A : Basis m n) (h u : ℕ) :
    PMF (Label m n h) :=
  (Draw.fairBits (NetTape.length n h)).bind fun x =>
    let a := NetTape.prepare A h x
    (MoveOne.replies S τ a).map fun w => (x,a,w,Moves.clip A u (a.finish w))

/-- The maximum ranges only over numerical prices at the indicated
pointer bit length. It is absent from the program and its memory. -/
noncomputable def allowance (S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (h u D pc : ℕ) :=
  (Finset.range (2^D.size)).sup fun P =>
    (Finset.range (2^D.size)).sup fun o =>
      MoveOne.cost S τ A X e P h pc o u + tailCost S A e P h u D pc

theorem price_le (hp : P ≤ D) (ho : o ≤ D) :
    MoveOne.cost S τ A X e P h pc o u + tailCost S A e P h u D pc ≤
      allowance S τ A X e h u D pc := by
  unfold allowance
  have mem (q : ℕ) (hq : q ≤ D) : q ∈ Finset.range (2^D.size) :=
    Finset.mem_range.mpr (hq.trans_lt (Nat.lt_size_self D))
  exact (Finset.le_sup (f := fun i =>
    MoveOne.cost S τ A X e P h pc i u + tailCost S A e P h u D pc) (mem o ho)).trans
    (Finset.le_sup (f := fun p => (Finset.range (2^D.size)).sup fun i =>
      MoveOne.cost S τ A X e p h pc i u + tailCost S A e p h u D pc) (mem P hp))

/-- While running, the budget reserves an increment for each remaining call.
The true frontier and destination are read back through the ABI. -/
def Ready (S : Program) (A : Basis m n) (X : Mat m n) (e : ℤ) (b h u D pc k : ℕ)
    (s : State) : Prop :=
  s.pc = nextPC pc S k ∧ s.halted = false ∧ WellFormed s ∧ k ≤ D ∧
    ∃ P o, Ports P b o u h k e X s.mem ∧ P + k*MoveOne.increment h A ≤ D

/-- The very visit producing the label precedes the fixed 20-step
continuation. The intermediate state includes the parser and tag words. -/
def Cycle (H S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n) (e : ℤ)
    (b h u D pc P o k : ℕ) (s : State) (y : Exit (Label m n h)) : Prop :=
  s.pc = pc ∧ Ports P b o u h (k+1) e X s.mem ∧
  ∃ ν, ∃ j : Exit (Coeff n), MoveOne.Run H S s P b o u h e X A τ ν ∧ j ∈ ν.support ∧
    Returned H S A X e P b o h u D pc k j y.state ∧
    y.value = MoveOne.observation P o h A j.state ∧ y.ticks = j.ticks + 20

noncomputable def body (H S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n)
    (e : ℤ) (b h u D pc : ℕ) : Traverse.Body Unit (Label m n h) where
  host := H
  cost := ⟨allowance S τ A X e h u D pc,allowance S τ A X e h u D pc⟩
  law := fun _ => trial S τ A h u
  ready := fun xs => Ready S A X e b h u D pc xs.length
  returned := fun _ s y => ∃ P o k, Cycle H S τ A X e b h u D pc P o k s y

/-- Each supported visit gets its own deterministic continuation in the
same host. Labelling an exit does not change its state or stopping time. -/
theorem once (site : Sites H S pc) (atHead : s.pc = pc)
    (p : Ports P b o u h (k+1) e X s.mem)
    (hi : P + (k+1)*MoveOne.increment h A ≤ D) (bd : k+1 ≤ D)
    (g : MoveOne.Run H S s P b o u h e X A τ ν) :
    ∃ μ : PMF (Exit (Label m n h)), Segment H s (allowance S τ A X e h u D pc) μ ∧
      μ.map Exit.value = trial S τ A h u ∧
      ∀ y ∈ μ.support, Ready S A X e b h u D pc k y.state ∧
        Cycle H S τ A X e b h u D pc P o k s y ∧
        y.state.time ≤ s.time + allowance S τ A X e h u D pc := by
  classical
  rw [Nat.succ_mul] at hi
  have hp : P ≤ D := by omega
  have ho := p.room.head.1.outputEnd
  have price := price_le (S := S) (τ := τ) (A := A) (X := X) (e := e)
    (h := h) (u := u) (pc := pc) hp (by omega : o ≤ D)
  have cont (j : Exit (Coeff n)) :
      ∃ z, j ∈ ν.support → Returned H S A X e P b o h u D pc k j z := by
    by_cases hj : j ∈ ν.support
    · obtain ⟨z,r⟩ := resume site atHead p hp bd g hj
      exact ⟨z,fun _ => r⟩
    · exact ⟨j.state,fun h => (hj h).elim⟩
  choose z valid using cont
  let f := fun j : Exit (Coeff n) =>
    Exit.mk (MoveOne.observation P o h A j.state) (z j) 20
  let μ := Flow.sequence ν (fun j => PMF.pure (f j))
  have charged := g.charged
  rw [atHead] at charged
  refine ⟨μ,Segment.weaken (charged.seq (fun j hj => IssuedClip.Flow.pure_segment
    (valid j hj).control.law (tail_ge S A e P h u D pc) _)) price,?_,?_⟩
  · rw [Flow.marginal]
    simp only [PMF.pure_map]
    exact g.joint
  · intro y hy
    obtain ⟨j,hj,hy⟩ := (PMF.mem_support_bind_iff ..).mp hy
    rw [PMF.pure_map] at hy
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
    have r := valid j hj
    have top := (g.cursor hj).2.1
    have tm := (g.result hj).time
    rw [atHead] at tm
    have last := r.control.time (by omega)
    refine ⟨⟨r.pc_eq,r.live,r.well,by omega,_,_,r.ports,by omega⟩,
      ⟨atHead,p,ν,j,g,hj,r,rfl,rfl⟩,?_⟩
    change (z j).time ≤ _
    omega

theorem step (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A) (site : Sites H S pc) :
    Traverse.Step (body H S (Rect.cost hs) A X e b h u D pc) := by
  constructor
  intro i is s r
  obtain ⟨atHead,live,well,bd,P,o,p,hi⟩ :=
    (show Ready S A X e b h u D pc (is.length+1) s from r)
  rw [nextPC,ite_eq_left (Nat.succ_pos _)] at atHead
  obtain ⟨ν,g⟩ := MoveOne.physical hs full pos rep p.entry live well
    (by rw [atHead]; exact site.draw)
  obtain ⟨μ,seg,law,after⟩ := once site atHead p hi bd g
  refine ⟨μ,seg,law,?_⟩
  intro y hy
  obtain ⟨r',cycle,time⟩ := after y hy
  exact ⟨r',⟨P,o,is.length,cycle⟩,time⟩

end CVPRelease.MoveStream
