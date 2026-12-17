import ExactCVP.ReleaseRoundStackBoundary

/-! # Rank zero, insufficient capacity and two genuinely PC-dependent slots -/

namespace CVPRelease.RoundStack.Boundary

open LinftySVP.Algorithm (State Program bits)
open RoundImage (Core Branches)
open Spec (Coeff)
open FlagImage (Stage)
open scoped RSA.Machine.Primitives

/-- The empty row is at the exclusive endpoint. Both pointers are copies of
the post-push frontier, with no worker allocation. -/
def copies : List Transfers.Link := [(r[217],r[212]), (r[225],r[212])]
def emptyBody := Transfers.program copies
def emptyBranches : Branches := ⟨emptyBody, emptyBody⟩

variable {m n pc F inc d : ℕ} {P : Program} {s a z : State}

theorem emptyLaw (p : PMF (Coeff 0)) : p = PMF.pure 0 := by
  have eq : (id : Coeff 0 → Coeff 0) = Function.const _ 0 :=
    funext fun _ => funext fun j => Fin.elim0 j
  rw [← PMF.map_id p, eq, PMF.map_const]

theorem emptyStage {r : Core m 0} (p : PMF (Coeff 0))
    (start : Start P r emptyBody pc F inc a) (room : 38 ≤ inc) :
    ∃ μ, Stage P a (Transfers.price copies r.top.size) p
      (Output emptyBody a (F+38) (F+inc) r.width) μ := by
  have ok : Transfers.valid copies := by
    simp [Transfers.valid, copies, Transfers.src, Transfers.dest, List.nodup_cons]
  have limit := start.capacity
  have fit : bits (a.mem 212) ≤ r.top.size := by
    rw [start.entry.cursor]
    exact Nat.size_le_size (show F+38 ≤ r.top by omega)
  have bound : Transfers.bounded copies r.top.size a.mem := by
    simp only [Transfers.bounded, copies, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fit, fit⟩
  obtain ⟨z, path, step, out⟩ := Transfers.execute ok bound start.live start.site
  have high (i : ℕ) (lo : 257 ≤ i) : z.mem i = a.mem i :=
    path.frame i (by simp [Transfers.touched, Transfers.writes, Transfers.dest, copies]; omega)
  have ptr : z.mem 217 = a.mem 212 := out (r[217],r[212]) (by decide)
  have endAt : z.mem 225 = a.mem 212 := out (r[225],r[212]) (by decide)
  rw [emptyLaw p]
  refine Stage.point step 0 ⟨⟨high 257 le_rfl, fun i lo _ => high i (by omega)⟩,
    path.live, ?_, F+38, F+38, ptr.trans start.entry.cursor, endAt.trans start.entry.cursor,
    le_rfl, by omega, ?_, ⟨start.entry.high, le_rfl, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩⟩
  · rw [emptyBody, Transfers.length, path.next]
  · have lo := start.entry.high
    exact fun i hi => (high i (by omega)).trans (start.entry.clean i hi)

/-- Exercise both real branch interfaces and the whole stochastic round at
rank zero. Every probability measure on this coefficient type is the same. -/
theorem rank_zero {r : Core m 0} (start : RoundImage.Start r pc s)
    (here : Guest.Placed P pc (program emptyBranches pc))
    (table : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length r.refs.N d
      r.source)
    (cold : 38 ≤ r.growth.direct) (hot : 38 ≤ r.growth.trial) :
    let k := Transfers.price copies r.top.size
    ∃ μ, Stage P s (total r emptyBranches pc k k) (PMF.pure 0)
      (SearchFork.reached (pc+585) r.inputLength r.top.size r.change) μ := by
  let k := Transfers.price copies r.top.size
  have one : Direct P r emptyBody (directPC pc) k :=
    fun _ _ _ _ h _ _ => emptyStage _ h cold
  have two : Paired P r emptyBody (pairedPC emptyBranches pc) k :=
    fun _ _ _ _ _ _ h _ _ _ => emptyStage _ h hot
  have run := handoff start here table one two
  have len : (program emptyBranches pc).length = 585 := by
    rw [RoundStack.length]
    have size (j : ℕ) : (emptyBody j).length = 3 := Transfers.length copies j
    change 579 + (emptyBody _).length + (emptyBody _).length = _
    rw [size, size]
  rw [len, emptyLaw (RoundImage.law r)] at run
  exact run

theorem short {body : RoundImage.Body} {y : Coeff n} {w : ℕ} (bad : inc < 38) :
    ¬ Output body a (F+38) (F+inc) w y z := by
  intro out
  obtain ⟨_, _, _, _, lo, hi, _⟩ := out.data
  omega

/-- At base 7 the direct worker occupies two words. The second worker is
therefore at 403 and occupies three. Both other placements give empty code. -/
def varying : Branches :=
  ⟨fun j => if j = 162 then [.const 20 1, .jmpPos 20 (j+2)] else [],
    fun j => if j = 403 then [.const 20 1, .const 21 2, .jmpPos 20 (j+3)] else []⟩

theorem relocation :
    directPC 7 = 162 ∧ pairedPC varying 7 = 403 ∧
    (program varying 7).length = 584 ∧ (program varying 8).length = 579 ∧
    ∀ P, Guest.Placed P 7 (program varying 7) →
      P[163]? = some (.jmpPos 20 164) ∧ P[405]? = some (.jmpPos 20 406) ∧
      P[283]? = some (.jmpPos 225 525) := by
  have cold : directPC 7 = 162 := rfl
  have hot : pairedPC varying 7 = 403 := by rw [paired_eq]; rfl
  have hot' : pairedPC varying 8 = 402 := by rw [paired_eq]; rfl
  refine ⟨cold, hot, ?_, ?_, ?_⟩
  · rw [RoundStack.length, pairedLength, hot]; rfl
  · rw [RoundStack.length, pairedLength, hot']; rfl
  · intro P site
    obtain ⟨left, right⟩ := slots site
    have edge := (sites site).1.join
    rw [cold] at left
    rw [hot] at right
    rw [jump_eq, score_eq, pairedLength, hot] at edge
    exact ⟨left 1 (by decide), right 2 (by decide), edge⟩

#print axioms copies
#print axioms emptyBody
#print axioms emptyBranches
#print axioms emptyStage
#print axioms rank_zero
#print axioms short
#print axioms varying
#print axioms relocation

end CVPRelease.RoundStack.Boundary
