import ExactCVP.ReleaseDualDedupRun

/-! # Local price and deterministic return in an arbitrary program -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {t : State} {P : Program} {L : ℕ}

/-- The common allowance is for pricing only. Each scan still uses its own width. -/
def window (F : ℕ) (X Y : IntTable r m) (D : IntTable r 2) : Window :=
  ⟨258, finish F r m,
    max (DistinctRows.width r m (max (dataWidth X) (dataWidth Y))) (dataWidth D), by decide⟩

theorem width_mono {w b : ℕ} (le : w ≤ b) :
    DistinctRows.width r m w ≤ DistinctRows.width r m b := by
  rw [DistinctRows.width_eq, DistinctRows.width_eq]
  exact max_le_max (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)) le) le_rfl

theorem window_fits (F : ℕ) (X Y : IntTable r m) (D : IntTable r 2) :
    let W := window F X Y D
    DistinctRows.width r m (dataWidth X) ≤ W.width ∧
    DistinctRows.width r m (dataWidth Y) ≤ W.width ∧ FitsTable (W.env 0).width D := by
  exact ⟨(width_mono (le_max_left ..)).trans (le_max_left ..),
    (width_mono (le_max_right ..)).trans (le_max_left ..),
    fun i j => data_word (((DedupPayload.dataWidth_fits D) i j).trans (le_max_right ..))⟩

theorem exact_run (l : Layout x y p F r m) (h : Input x y p F X Y D s) :
    ∃ v k, Trace (window F X Y D) x y p F X Y D s v k := by
  obtain ⟨hw, hz, wide⟩ := window_fits F X Y D
  exact exact_in l h le_rfl hw hz wide

theorem runs (l : Layout x y p F r m) (h : Input x y p F X Y D s) :
    Runs (window F X Y D) dualDedup s (ticks X Y) (writes x y F X Y) (Result F X Y D) := by
  obtain ⟨v, k, tr⟩ := exact_run l h
  exact ⟨v, k, tr.path.steps, tr.bound, tr.result, tr.path.frame, tr.path.writes⟩

/-- Also applies to untyped or repeated payload words, with no fit premise. -/
theorem from_memory (l : Layout x y p F r m) (h : Args x y p F r m s) :
    let X := Edge.tableView s x r m
    let Y := Edge.tableView s y r m
    let D := Edge.tableView s p r 2
    Runs (window F X Y D) dualDedup s (ticks X Y) (writes x y F X Y) (Result F X Y D) :=
  runs l ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The 27 direct instructions include the allocator twice. -/
def rate (m w z : ℕ) := 27 + autoRate m w + autoRate m z

theorem rate_eq (m w z : ℕ) :
    rate m w z = 303 + 13*(w+z) + 66*m + 65*((w+z+2)*m) := by
  unfold rate autoRate DedupPayload.rate DistinctRows.rate
  ring

theorem ticks_le (X Y : IntTable r m) :
    ticks X Y ≤ (r+1)*rate m (dataWidth X) (dataWidth Y) := by
  have hx := (DedupPayload.autoTicksFor_le (m := m) (w := dataWidth X)
    (kept_le X)).trans (DedupPayload.autoTicks_le ..)
  have hy := (DedupPayload.autoTicksFor_le (m := m) (w := dataWidth Y)
    (kept_le Y)).trans (DedupPayload.autoTicks_le ..)
  rw [rate, Nat.mul_add, Nat.mul_add, ticks, passTicks, passTicks]
  omega

/-- The address width need not contain any unselected table sizes or scratch limits. -/
theorem finish_le (l : Layout x y p F r m) : finish F r m ≤ 8*F := by
  have := l.mid.bound
  have := l.pairs.bound
  rw [finish_eq]
  omega

def timeBound (r m w z b A : ℕ) :=
  DedupPayload.bitCost r m (max w z) b A (rate m w z)

theorem time_formula (r m w z b A : ℕ) :
    timeBound r m w z b A =
      (1 + 3*A + Nat.pow ((max w z)*m + m + max w z + b + 2*A + 3) 2) *
      ((r+1)*(303 + 13*(w+z) + 66*m + 65*((w+z+2)*m))) := by
  rw [timeBound, DedupPayload.bitCost, rate_eq, DistinctRows.wordBound]

theorem charge_le (l : Layout x y p F r m) (bound : k ≤ ticks X Y) (D : IntTable r 2)
    (L : ℕ) :
    let A := addressBits (max (finish F r m) L)
    (window F X Y D).unit L * k ≤ timeBound r m (dataWidth X) (dataWidth Y) (dataWidth D) A :=
  DedupPayload.charge_le
    (pass_layout (W := window F X Y D) l.mid l.pairs (le_advance (advance F r m) r m))
    le_rfl (bound.trans (ticks_le X Y)) L

/-- The caller receives the actual duration, PC and clock, alongside the
memory-level cut points, deterministic run, and a frame at every prefix. -/
structure Returned (x y p F : ℕ) {r m : ℕ} (X Y : IntTable r m) (D : IntTable r 2)
    (P : Program) (t v : State) (k : ℕ) : Prop extends
    DistinctRows.Placed (window F X Y D) (t.pc+663) dualDedup P t v k (ticks X Y)
      (writes x y F X Y) where
  trace : Trace (window F X Y D) x y p F X Y D t.mem v.mem k
  returnPC : v.pc = t.pc+663
  linear : k ≤ (r+1)*rate m (dataWidth X) (dataWidth Y)
  priced : v.time ≤ t.time + timeBound r m (dataWidth X) (dataWidth Y) (dataWidth D)
    (addressBits (max (finish F r m) (t.pc+663)))
  saved : ∀ j ≤ k, ∀ b ∈ (run P j t).support, Preserved F X Y t.mem b.mem

theorem placed (l : Layout x y p F r m) (h : Input x y p F X Y D t.mem)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    ∃ v k, Returned x y p F X Y D P t v k ∧ Result F X Y D v.mem := by
  obtain ⟨s, k, tr⟩ := exact_run l h
  obtain ⟨v, pc, running, out, span, time, pre, fr⟩ :=
    tr.path.placed (post := fun s => Trace (window F X Y D) x y p F X Y D t.mem s k)
      tr P t rfl live code (t.pc+663) le_rfl
  have paid := time.trans (Nat.add_le_add_left (charge_le l tr.bound D (t.pc+663)) _)
  exact ⟨v, k, ⟨⟨tr.bound, span.run, pc, running, span, time,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ tr.bound) _),
    out.path.frame, tr.path.writes, pre, fr⟩, out, pc, tr.bound.trans (ticks_le ..),
    paid, fun j hj b hb => preserved l.high (fr j hj b hb)⟩, out.result⟩

theorem from_memory_placed (l : Layout x y p F r m) (h : Args x y p F r m t.mem)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let X := Edge.tableView t.mem x r m
    let Y := Edge.tableView t.mem y r m
    let D := Edge.tableView t.mem p r 2
    ∃ v k, Returned x y p F X Y D P t v k ∧ Result F X Y D v.mem :=
  placed l ⟨h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ live code

#print axioms window
#print axioms ticks
#print axioms rate
#print axioms timeBound
#print axioms width_mono
#print axioms window_fits
#print axioms rate_eq
#print axioms ticks_le
#print axioms finish_le
#print axioms time_formula
#print axioms exact_run
#print axioms runs
#print axioms from_memory
#print axioms charge_le
#print axioms placed
#print axioms from_memory_placed

end CVPRelease.DualDedup
