import ExactCVP.ReleaseRoundStackStage

/-! # The two local obligations and the full round caller interface -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Program State)
open RoundImage (Core Body Branches Base Begin Back directLaw pairLaw)
open Spec (Coeff)
open GridRAM (PairAt)
open FlagImage (Stage)
open TurnTable (Request)

variable {m n : ℕ}

/-- Direct trials need the current raw width and zero margin. The location
parameter is the actual worker PC, after the push. -/
def Direct (P : Program) (r : Core m n) (body : Body) (pc k : ℕ) : Prop :=
  ∀ F a i (hi : i < r.refs.xs.length),
    Start P r body pc F r.growth.direct a →
    PairAt a.mem 152 r.refs.xs[i] → PairAt a.mem 154 (0,1) →
    ∃ μ, Stage P a k (directLaw r r.refs.xs[i])
      (Output body a (F+38) (F+r.growth.direct) r.width) μ

/-- A paired trial receives the hot width, cold width and unreduced margin.
Its law is the original paired law, with no input for preceding winners. -/
def Paired (P : Program) (r : Core m n) (body : Body) (pc k : ℕ) : Prop :=
  ∀ F a i j (hi : i < r.refs.xs.length) (hj : j < r.refs.ys.length),
    Start P r body pc F r.growth.trial a →
    PairAt a.mem 152 r.refs.ys[j] → PairAt a.mem 156 r.refs.xs[i] →
    PairAt a.mem 154 (r.refs.labels*r.refs.xs[i].1,r.refs.xs[i].2) →
    ∃ μ, Stage P a k (pairLaw r r.refs.xs[i] r.refs.ys[j])
      (Output body a (F+38) (F+r.growth.trial) r.width) μ

variable {r : Core m n} {P : Program} {b : Branches} {pc F d D H : ℕ}
    {s : State} {rs : List Request} {x : Option (Coeff n)}

theorem direct (base : Base r) (worker : Direct P r b.direct (directPC pc) D)
    (i : ℕ) (hi : i < r.refs.xs.length) (entry : Begin r rs d F r.growth.direct x s)
    (addr : s.pc = RoundImage.cold pc) (here : Guest.Placed P s.pc (wrap b.direct s.pc))
    (width : PairAt s.mem 152 r.refs.xs[i]) (margin : PairAt s.mem 154 (0,1)) :
    ∃ a μ ν, Trial P r b.direct s F r.growth.direct D (directLaw r r.refs.xs[i]) a μ ν := by
  apply trial base entry here
  intro a pushed start
  rw [addr] at start
  exact worker F a i hi start (pair pushed (by decide) (by decide) width)
    (pair pushed (by decide) (by decide) margin)

theorem paired (base : Base r) (worker : Paired P r b.paired (pairedPC b pc) H)
    (i j : ℕ) (hi : i < r.refs.xs.length) (hj : j < r.refs.ys.length)
    (entry : Begin r rs d F r.growth.trial x s)
    (addr : s.pc = RoundImage.hot (branches b) pc)
    (here : Guest.Placed P s.pc (wrap b.paired s.pc))
    (hot : PairAt s.mem 152 r.refs.ys[j]) (cold : PairAt s.mem 156 r.refs.xs[i])
    (margin : PairAt s.mem 154 (r.refs.labels*r.refs.xs[i].1,r.refs.xs[i].2)) :
    ∃ a μ ν, Trial P r b.paired s F r.growth.trial H
      (pairLaw r r.refs.xs[i] r.refs.ys[j]) a μ ν := by
  apply trial base entry here
  intro a pushed start
  rw [addr] at start
  exact worker F a i j hi hj start (pair pushed (by decide) (by decide) hot)
    (pair pushed (by decide) (by decide) cold) (pair pushed (by decide) (by decide) margin)

/-- Both site assumptions come from the caller. The direct return is the
single join instruction and the paired return is the scorer's first instruction. -/
theorem calls (base : Base r) (cold : Direct P r b.direct (directPC pc) D)
    (hot : Paired P r b.paired (pairedPC b pc) H) :
    RoundImage.Calls P r (branches b) pc (fee r D) (fee r H) := by
  constructor
  · intro rs d F x s i hi entry addr here q margin
    obtain ⟨_, _, ν, path⟩ := direct (b := b) base cold i hi entry addr here q margin
    have out := path.back
    rw [addr] at out
    exact ⟨ν, out⟩
  · intro rs d F x s i j hi hj entry addr here q u margin
    obtain ⟨_, _, ν, path⟩ := paired base hot i j hi hj entry addr here q u margin
    have out := path.back
    rw [addr] at out
    exact ⟨ν, out⟩

noncomputable def total (r : Core m n) (b : Branches) (pc D H : ℕ) :=
  RoundImage.costAll r (branches b) pc (fee r D) (fee r H)

/-- The chronological fold charges a pair of stack fragments exactly once
per direct or paired trial. The singleton fallback and close have no stack. -/
theorem total_eq (r : Core m n) (b : Branches) (pc D H : ℕ) :
    total r b pc D H = RoundImage.costAll r (branches b) pc D H +
      (r.refs.xs.length + r.refs.xs.length * r.refs.ys.length * r.refs.N) * (2 * side r) := by
  simp only [total, RoundImage.costAll, TrialFold.bill, RoundImage.fees, fee]
  ring

/-- Complete the round and feed the transport interface at the real end PC. -/
theorem handoff (h : RoundImage.Start r pc s) (site : Guest.Placed P pc (program b pc))
    (table : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N d
      r.source)
    (cold : Direct P r b.direct (directPC pc) D)
    (hot : Paired P r b.paired (pairedPC b pc) H) :
    ∃ μ, Stage P s (total r b pc D H) (RoundImage.law r)
      (SearchFork.reached (pc+(program b pc).length) r.inputLength r.top.size r.change) μ :=
  RoundImage.handoff h site table (calls h.base cold hot)

#print axioms direct
#print axioms paired
#print axioms calls
#print axioms total_eq
#print axioms handoff

end CVPRelease.RoundStack
