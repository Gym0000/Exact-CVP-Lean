import ExactCVP.ReleaseRectangleAdvance

/-! # A schedule turn using the same subcubic solver and the same back edge -/
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program State Memory)
open CVP.Parameters
open CVP.Checks.AVW.Minimum (Coord)
open CVPRelease.ScheduleRAM
open Adaptive (Charge)
open FullTile (Locations)
open CVPRelease.Flow

variable {a b c d n w pc K B : ℕ} {J : Split.IntInput a b c d} {l : Locations}
    {H Z : Program} {T : ℕ → ℕ} {ρ δ : ℝ} {plan : Schedule}

def visitPrice (plan : Schedule) (K w n d B pc len : ℕ) :=
  BlockVisit.factor K w n d (Arena.width B w) (pc+8).size len * Meter.tile plan n

def turnPrice (plan : Schedule) (K w n d B pc len a b c : ℕ) : Charge :=
  let work := visitPrice plan K w n d B pc len
  let extra := afterCap pc a b c (Arena.width B w)
  ⟨8 + (work+extra.ticks),(budget 8 (indexWidth a b c)).time + (work+extra.time)⟩

theorem step (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (pos : 0 < 2^block n) (rows : FullTile.Bounds w J)
    (sizes : FullTile.Sizes a b c l.pad (2^block n) d B)
    (pl : Sites H pc Z) (original : Memory) :
    Traverse.Step (driver H Z T J pos (turnPrice plan K w n d B pc Z.length a b c)
      (ready pc Z l J (2^block n) w original)) := by
  constructor
  intro g xs s atHead
  obtain ⟨loc,rem,⟨i,p,r⟩,⟨q,old⟩⟩ := atHead
  have start : s.pc = pc := loc
  have place : Guest.Placed H s.pc headerCode := by rw [start]; exact pl.header
  obtain ⟨u,pre,r',go,more,positive⟩ := r.start pos rows rem old place
  have base : u.pc = pc+8 := by rw [pre.next,start]
  have here : Guest.Placed H u.pc (BlockVisit.code u.pc Z) := by rw [base]; exact pl.visit
  have small := Arena.uniform sizes J pos r.high
    (show i ≤ (Split.schedule a b c (2^block n)).length by rw [← count_eq]; exact r.cur.cur.le)
  obtain ⟨μ,seg,law,valid⟩ := BlockVisit.paid fit calls rate go small
    (show u.pc.size ≤ (pc+8).size by rw [base]) here
  let post (y : Exit (Option (Coord (2^block n)))) (t : State) (_ : Charge) :=
    ready pc Z l J (2^block n) w original xs t ∧
      Incumbent.Cached J (BlockVisit.change J pos g q y.value) t.mem
  obtain ⟨ν,lastRun,lastLaw,ok⟩ := Flow.postprocess seg ((J.search pos).candidate g) post
    (cap := afterCap pc a b c (Arena.width B w)) (E := epilogueWrites)
    (fun y hy => advance r' positive (valid y hy).1 rows sizes more base pl)
  rw [law] at lastLaw
  refine ⟨_,lastRun.prepend pre.run_eq,?_,?_⟩
  · rw [PMF.map_comp]
    change ν.map Exit.value = (J.search pos).trial Z T g
    unfold Split.Search.trial
    exact lastLaw
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨y,hy,cost,mv,⟨next,saved⟩,_,val⟩ := ok v hv
    refine ⟨next,?_,?_⟩
    · intro prev hp
      have eq : prev = q := hp.observe_eq.symm.trans old.observe_eq
      change Incumbent.Cached J (Split.prefer J.cost prev v.value) v.state.mem
      rw [eq,val]
      exact saved
    · have time := (valid y hy).2.2.1
      have setup : u.time ≤ s.time + (budget 8 (indexWidth a b c)).time := pre.paid
      have all := (Nat.add_le_add (time.trans (Nat.add_le_add_right setup _)) mv.bound.2)
      rw [Nat.add_assoc, Nat.add_assoc] at all
      exact mv.path.time.le.trans all

#print axioms step
end CVPRelease.Rectangle
