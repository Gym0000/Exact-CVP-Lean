import ExactCVP.ReleaseRoundEnds

/-! # Interfaces to the two placed trial bodies and their common score site -/
namespace CVPRelease.RoundImage
open LinftySVP.Algorithm (Program State Memory WellFormed)
open Spec (Coeff)
open TurnTable (Request)
open GroupWinner (Resident)
open TurnWinner (Invariant)
open FlagImage (Local Stage)
open OnlineLimit (improve)

variable {m n : ℕ}

/-- Caller state after consuming the descriptor but before either
trial body begins. The unused reservation includes the current call. -/
structure Begin (r : Core m n) (rs : List Request) (d F inc : ℕ)
    (x : Option (Coeff n)) (s : State) : Prop where
  live : s.halted = false
  well : WellFormed s
  tail : Tail r rs d s.mem
  prev : Invariant F r.width r.B r.t x s.mem
  ptr : s.mem 212 = (F:ℤ)
  clean : Guest.Clean F s.mem
  floor : r.floor ≤ F
  capacity : F + inc + r.charge rs ≤ r.top

/-- The selected coefficient must be read from a real address. No shape,
order or probability premise on temporary tables is used after handback. -/
structure Back (r : Core m n) (dest F inc : ℕ) (s : State)
    (row : Coeff n) (z : State) : Prop where
  location : z.pc = dest
  live : z.halted = false
  well : WellFormed z
  hold : Old F s.mem z.mem
  cursor : z.mem 150 = s.mem 150
  left : z.mem 151 = s.mem 151
  tag : z.mem 169 = s.mem 169
  best : z.mem 170 = s.mem 170
  val : z.mem 171 = s.mem 171
  data : ∃ p G : ℕ, z.mem 217 = (p:ℤ) ∧ z.mem 225 = (G:ℤ) ∧ F ≤ G ∧ G ≤ F+inc ∧
    Guest.Clean G z.mem ∧ Resident G r.width z.mem (p,row)

noncomputable def directLaw (r : Core m n) (q : Grid.Width) :=
  GridArgs.directCall r.B r.t RecPlan.fair r.source (GridSolve.decode q)

noncomputable def pairLaw (r : Core m n) (u q : Grid.Width) :=
  GridArgs.hotTrial r.B r.t RecPlan.fair r.source r.search
    (GridArgs.margin r.source (GridSolve.decode u)) (GridSolve.decode q)

structure Calls (P : Program) (r : Core m n) (b : Branches)
    (pc directCost pairedCost : ℕ) : Prop where
  direct : ∀ rs d F x s i (hi : i < r.refs.xs.length),
    Begin r rs d F r.growth.direct x s → s.pc = cold pc →
    Guest.Placed P s.pc (b.direct s.pc) →
    GridRAM.PairAt s.mem 152 r.refs.xs[i] → GridRAM.PairAt s.mem 154 (0,1) →
    ∃ μ, Stage P s directCost (directLaw r r.refs.xs[i])
        (Back r (jump b pc) F r.growth.direct s) μ
  paired : ∀ rs d F x s i j (hi : i < r.refs.xs.length) (hj : j < r.refs.ys.length),
    Begin r rs d F r.growth.trial x s → s.pc = hot b pc →
    Guest.Placed P s.pc (b.paired s.pc) →
    GridRAM.PairAt s.mem 152 r.refs.ys[j] →
    GridRAM.PairAt s.mem 156 r.refs.xs[i] →
    GridRAM.PairAt s.mem 154 (r.refs.labels*r.refs.xs[i].1,r.refs.xs[i].2) →
    ∃ μ, Stage P s pairedCost (pairLaw r r.refs.xs[i] r.refs.ys[j])
        (Back r (score b pc) F r.growth.trial s) μ

def directJump (r : Core m n) (b : Branches) (pc : ℕ) :=
  SmallDispatch.branchFee (score b pc) r.top.size

variable {r : Core m n} {b : Branches} {s z v : State} {P : Program}
    {pc d F inc : ℕ} {rs : List Request} {x : Option (Coeff n)} {y : Coeff n}

theorem candidate (base : Base r) (h : Begin r rs d F inc x s)
    (out : Back r (score b pc) F inc s y z) : Candidate r b pc rs x d y z := by
  obtain ⟨p,G,ptr,top,lo,hi,clean,row⟩ := out.data
  have old : Old r.floor s.mem z.mem := ⟨out.hold.regs,
    fun i high lt => out.hold.high _ high (lt.trans_le h.floor),out.hold.link⟩
  have tail := h.tail.restore base old out.cursor out.left
  have code := h.capacity
  exact ⟨out.location,out.live,out.well,tail,p,G,ptr,top,h.floor.trans lo,by omega,
    clean,row,h.prev.keep lo le_rfl out.hold.high out.tag out.best out.val⟩

theorem return_direct (base : Base r) (loc : Sites P b pc)
    (h : Begin r rs d F inc x s) (out : Back r (jump b pc) F inc s y z) :
    ∃ v, Local P z v (directJump r b pc) ∧ Candidate r b pc rs x d y v := by
  obtain ⟨p,G,ptr,top,lo,hi,clean,row⟩ := out.data
  have big := h.capacity
  have pos : 0 < G := (by decide : 0 < 265).trans_le (base.floor.trans (h.floor.trans lo))
  have limit : G ≤ r.top := by omega
  have fetch : P[z.pc]? = some (.jmpPos 225 (score b pc)) := by rw [out.location];exact loc.join
  obtain ⟨v,run,eq,whereAt⟩ := SmallDispatch.branch 225 (by decide) top
    (Nat.size_le_size limit) out.live fetch
  rw [ite_eq_left pos] at whereAt
  refine ⟨v,run,candidate base h ?_⟩
  exact ⟨whereAt,run.live,run.well out.well,eq.symm ▸ out.hold,eq.symm ▸ out.cursor,
    eq.symm ▸ out.left,eq.symm ▸ out.tag,eq.symm ▸ out.best,eq.symm ▸ out.val,eq.symm ▸ out.data⟩

theorem compute (base : Base r) (loc : Sites P b pc)
    {μ : PMF (CVPRelease.Flow.Exit (Coeff n))} {p : PMF (Coeff n)} {k : ℕ}
    (h : Stage P s k p (Candidate r b pc rs x d) μ) :
    ∃ ν, Stage P s (k+scoreFee r b pc) p
      (fun a => Ready r pc rs (improve r.B r.t x (some a))) ν := by
  obtain ⟨ν,more⟩ := h.next (c:=scoreFee r b pc)
    (after:=fun a => Ready r pc rs (improve r.B r.t x (some a))) id
    (fun _ _ a => update base loc a)
  rw [PMF.map_id] at more
  exact ⟨ν,more⟩

#print axioms candidate
#print axioms return_direct
#print axioms compute
end CVPRelease.RoundImage
