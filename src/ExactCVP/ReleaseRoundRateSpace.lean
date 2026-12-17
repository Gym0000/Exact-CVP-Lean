import ExactCVP.ReleaseRoundRateFees

/-!
# The exact reservation for a committed table

Only direct, trial and fallback descriptors allocate. The close fee in
the growth record is immaterial. Each of the three allowances has its
own binary width bound, independent of the corresponding time budget.
-/
namespace CVPRelease.RoundRate

open RoundImage (Core Branches)
open CVP.Parameters (Cost HasRate Schedule Fits alpha beta gamma cold hot)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open LinftySVP.Algorithm (State Program WellFormed)
open InputBounds (W W_rate)
open FinishRate (size_add size_mul size_rate max_rate)
open LinkRate (const_rate mul_zero_rate scale_rate)

variable {m n L X d pc : ℕ} {r : Core m n} {c : Schedule} {ρ δ : ℝ}
    {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {S : Program} {U : Cost}

/-- Two numerical prices and five independent width bounds. -/
structure Limits where
  direct : Cost
  trial : Cost
  width : Cost
  floorBits : Cost
  directBits : Cost
  trialBits : Cost
  fallbackBits : Cost

structure Rates (c : Schedule) (p : Limits) : Prop where
  direct : HasRate p.direct (1 - alpha c)
  trial : HasRate p.trial (1 - gamma c)
  width : HasRate p.width 0
  floorBits : HasRate p.floorBits 0
  directBits : HasRate p.directBits 0
  trialBits : HasRate p.trialBits 0
  fallbackBits : HasRate p.fallbackBits 0

variable {p : Limits}

/-- Any smaller time exponents are admissible as well. -/
theorem Rates.of_le {u v : ℝ} (hd : HasRate p.direct u) (ld : u ≤ 1 - alpha c)
    (hh : HasRate p.trial v) (lh : v ≤ 1 - gamma c) (hw : HasRate p.width 0)
    (hf : HasRate p.floorBits 0) (ha : HasRate p.directBits 0) (hb : HasRate p.trialBits 0)
    (hz : HasRate p.fallbackBits 0) : Rates c p :=
  ⟨hd.raise ld, hh.raise lh, hw, hf, ha, hb, hz⟩

/-- Pointwise information about a core before its endpoint is chosen. -/
structure Sized (p : Limits) (r : Core m n) (L : ℕ) : Prop where
  width : r.width ≤ p.width n L
  floor : r.floor.size ≤ p.floorBits n L
  direct : r.growth.direct.size ≤ p.directBits n L
  trial : r.growth.trial.size ≤ p.trialBits n L
  fallback : r.growth.fallback.size ≤ p.fallbackBits n L

/-- A bound on the actual number of paired visits, with one copy factor. -/
def trials (c : Schedule) : Cost := fun n L => W L * TrialTable.copies c n

theorem copies_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => TrialTable.copies c n) (beta c) :=
  mul_zero_rate (scale_rate 32 (JoinEnvelope.labels_rate fit)) (const_rate 4)

theorem trials_rate (fit : Fits c ρ δ) : HasRate (trials c) (beta c) := by
  have h := W_rate.mul (copies_rate fit)
  rw [zero_add] at h
  exact h

/-- These equalities concern occurrence counts, with no deduplication. -/
structure Accepted (r : Core m n) (B : Basis m n) (c : Schedule) : Prop where
  left : r.refs.xs.length = (TrialTable.coldPairs B c).length
  right : r.refs.ys.length = (TrialTable.hotPairs B c).length
  copies : r.refs.N = TrialTable.copies c n

/-- Reading both sets of dimensions from the same signed ports suffices. -/
theorem Accepted.of_arrays (a : TrialTable.Arrays B c X r.source)
    (ports : TurnTable.Inputs r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length
      r.refs.N r.source) : Accepted r B c :=
  ⟨Int.natCast_inj.mp (ports.cold.symm.trans a.args.cold),
    Int.natCast_inj.mp (ports.hot.symm.trans a.args.hot),
    Int.natCast_inj.mp (ports.copies.symm.trans a.args.copies)⟩

theorem Accepted.positions (h : Accepted r B c) :
    r.refs.xs.length = (GridSolve.positions B (cold c n)).length ∧
    r.refs.ys.length = (GridSolve.positions B (hot c n)).length ∧
    paired r = JoinEnvelope.repetitions B c := by
  have l := h.left.trans (TrialTable.lengths B c).1
  have u := h.right.trans (TrialTable.lengths B c).2
  refine ⟨l, u, ?_⟩
  rw [paired, l, u, h.copies, Nat.mul_assoc]
  rfl

structure Counts (c : Schedule) (r : Core m n) (L : ℕ) : Prop where
  rows : m ≤ L
  left : r.refs.xs.length ≤ W L
  right : r.refs.ys.length ≤ W L
  product : r.refs.xs.length * r.refs.ys.length ≤ W L
  copies : r.refs.N = TrialTable.copies c n

theorem Accepted.counts (h : Accepted r B c) (rows : m ≤ L)
    (grid : InputBounds.GridBounds B L) : Counts c r L := by
  obtain ⟨l,u,_⟩ := h.positions
  refine ⟨rows, l.le.trans (grid.filtered _), u.le.trans (grid.filtered _), ?_, h.copies⟩
  rw [l,u]
  exact grid.pairs _ _

/-- Independence controls the replay even for arbitrary tapes. -/
theorem Accepted.replay_counts (h : Accepted r (replay A x n).basis c)
    (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) :
    Counts c r (cvpBits A t).length := by
  have old := InputBounds.input full t
  exact h.counts old.rows (old.beforeTables (old.state x n)).grid

theorem supported_counts (full : LinearIndependent ℚ A.col)
    (history : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (a : TrialTable.Arrays (replay A x n).basis c X r.source)
    (out : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length
      r.refs.N d r.source) (t : Fin m → ℚ) :
    Counts c r (cvpBits A t).length := by
  have orig := (InputBounds.all_histories full t history).2 n
  exact (Accepted.of_arrays a out.args).counts orig.original.rows orig.grid

theorem Counts.paired_le (h : Counts c r L) : paired r ≤ trials c n L := by
  rw [paired, h.copies]
  exact Nat.mul_le_mul_right _ h.product

theorem script_length (r : Core m n) :
    r.script.length = r.refs.xs.length + 1 + paired r := TurnTable.requests_length ..

/-- The terminal fee cancels even when it is nonzero. -/
theorem charge_eq (r : Core m n) :
    r.charge r.script = r.refs.xs.length*r.growth.direct +
      (r.growth.fallback + paired r*r.growth.trial) := by
  apply Nat.add_right_cancel (m := r.growth.done)
  change ((TurnTable.requests _ _ _ _ _).map (TrialFold.fee r.growth)).sum + _ = _
  rw [TrialFold.prices, TrialFold.bill]
  simp only [paired, Nat.mul_assoc]

/-- Replace the unused input ceiling by the exact reservation. -/
def reserve (r : Core m n) : Core m n := {r with top := r.floor + r.charge r.script}

theorem endpoint (r : Core m n) :
    (reserve r).top = r.floor + (r.refs.xs.length*r.growth.direct +
      (r.growth.fallback + paired r*r.growth.trial)) :=
  congrArg (r.floor + ·) (charge_eq r)

/-- Numerical versions of the endpoint and the exact bill. They need
only the two lengths and the copy count from the five input ports. -/
def frontier (floor x y N : ℕ) (g : TrialFold.Fees) :=
  floor + (x*g.direct + (g.fallback + x*y*N*g.trial))

def exactPrice (b : Branches) (pc floor x y N : ℕ) (g : TrialFold.Fees)
    (w m n D H : ℕ) :=
  total (feesAt b pc (ShortBits.width (frontier floor x y N g)) w m n D H) x (x*y*N)

theorem exactPrice_eq (r : Core m n) (b : Branches) (pc D H : ℕ) :
    RoundImage.costAll (reserve r) b pc D H =
      exactPrice b pc r.floor r.refs.xs.length r.refs.ys.length r.refs.N r.growth
        r.width m n D H := by
  rw [costAll_eq, endpoint, exactPrice, ShortBits.width_eq]
  rfl

theorem room (r : Core m n) :
    (reserve r).floor + (reserve r).charge (reserve r).script ≤ (reserve r).top := le_rfl

/-- Any admissible ceiling for the same data dominates this one. -/
theorem least (h : r.floor + r.charge r.script ≤ r.top) : (reserve r).top ≤ r.top := h

/-- A binary sum needs at most one carry. -/
def plusBits (a b : ℕ) := max a b + 1

def growthBits (c : Schedule) (p : Limits) : Cost := fun n L =>
  plusBits (ShortBits.width (W L) + p.directBits n L)
    (plusBits (p.fallbackBits n L) (ShortBits.width (trials c n L) + p.trialBits n L))

def topBits (c : Schedule) (p : Limits) : Cost := fun n L =>
  plusBits (p.floorBits n L) (growthBits c p n L)

theorem plusBits_le {u v a b : ℕ} (hu : u.size ≤ a) (hv : v.size ≤ b) :
    (u+v).size ≤ plusBits a b :=
  (size_add u v).trans (Nat.add_le_add_right (max_le_max hu hv) _)

theorem growth_le (h : Counts c r L) (s : Sized p r L) :
    (r.charge r.script).size ≤ growthBits c p n L := by
  rw [charge_eq, growthBits, ShortBits.width_eq, ShortBits.width_eq]
  exact plusBits_le ((size_mul ..).trans (Nat.add_le_add (Nat.size_le_size h.left) s.direct))
    (plusBits_le s.fallback
      ((size_mul ..).trans (Nat.add_le_add (Nat.size_le_size h.paired_le) s.trial)))

theorem top_le (h : Counts c r L) (s : Sized p r L) :
    (reserve r).top.size ≤ topBits c p n L :=
  plusBits_le s.floor (growth_le h s)

/-- In particular, the same bound applies to every live cursor for which
the loop maintains its outstanding reservation. -/
theorem cursor_le (h : Counts c r L) (s : Sized p r L)
    {rs : List TurnTable.Request} {F : ℕ} (cap : F + r.charge rs ≤ (reserve r).top) :
    F.size ≤ topBits c p n L :=
  (Nat.size_le_size (Nat.le_of_add_right_le cap)).trans (top_le h s)

theorem plusBits_rate {f g : Cost} (hf : HasRate f 0) (hg : HasRate g 0) :
    HasRate (fun n L => plusBits (f n L) (g n L)) 0 :=
  (max_rate hf hg).add (const_rate 1)

theorem width_rate {f : Cost} {u : ℝ} (hf : HasRate f u) :
    HasRate (fun n L => ShortBits.width (f n L)) 0 := by
  simp only [ShortBits.width_eq]
  exact size_rate hf

theorem growthBits_rate (fit : Fits c ρ δ) (h : Rates c p) : HasRate (growthBits c p) 0 :=
  plusBits_rate ((width_rate W_rate).add h.directBits)
    (plusBits_rate h.fallbackBits ((width_rate (trials_rate fit)).add h.trialBits))

theorem topBits_rate (fit : Fits c ρ δ) (h : Rates c p) : HasRate (topBits c p) 0 :=
  plusBits_rate h.floorBits (growthBits_rate fit h)

theorem reserve_base (h : RoundImage.Base r) : RoundImage.Base (reserve r) :=
  ⟨h.source, h.change, h.dst, h.cold, h.hot, h.lc, h.lh, h.left, h.right,
    h.labels, h.level, h.scale, h.sizes, h.fallback⟩

/-- The initial tail is built from the actual output of the table writer.
The only cleanliness premise concerns the given starting frontier. -/
theorem start {s : State} (base : RoundImage.Base r) (here : s.pc = pc)
    (live : s.halted = false) (well : WellFormed s) (source : s.mem = r.source)
    (out : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length
      r.refs.N d r.source) (high : 265 ≤ d) (free : s.mem 212 = (r.floor : ℤ))
    (clean : Guest.Clean r.floor s.mem) : RoundImage.Start (reserve r) pc s := by
  have table := NextTurn.of_result out (by omega) base.left base.right
  have endAt : d + 3*r.script.length = r.floor := by
    rw [RoundImage.Core.script, TurnTable.requests_length]
    exact Int.natCast_inj.mp (out.next.symm.trans (source ▸ free))
  refine ⟨reserve_base base, here, live, well, ⟨d, ?_⟩, free, clean, room r⟩
  rw [source]
  exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩, high, endAt.le, table⟩

end CVPRelease.RoundRate
