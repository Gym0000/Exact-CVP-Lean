import ExactCVP.ReleaseRisePriceWords

/-! # Prerequisites for the single installed emission image -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open SpineLaw (Table)
open SpineBudget (residual rowLimit)
open FlagImage (Stage)

variable {m n d b unit g j : ℕ} {x : Input m n} {P body : Program}
  {entry u : State} {xs : Table} {hj : j+1 < x.frames.length}

/-- Common hypotheses before installation. The split d is independent of
the record address x.d. No search quality or probability premise occurs. -/
structure Conditions (x : Input m n) (entry : State) (d b : ℕ) : Prop where
  start : Start x entry
  actual : CacheFor x
  bounds : Bounds x b
  pc : entry.pc.size ≤ b
  allowed : GridSolve.allowed x.A d x.variance = true

theorem Conditions.fields (c : Conditions x entry d b) : x.fieldBits ≤ RisePrice.fields b :=
  fields_le c.start c.actual c.bounds

/-- Polynomial in input widths and the bit length G of the increment.
It covers the ForestArgs meter even if the free pointer is exponential. -/
def argBits (b G : ℕ) := 46 + 4*b + Nat.pow (2*b) 3 + addrBits b G + (b+8)

theorem slot_le (c : Conditions x entry d b) : (slot entry.pc).size ≤ b+8 := by
  rw [slot,header,Nat.add_assoc]
  exact ScalarBounds.size_add (c.pc.trans (Nat.le_add_right b 7))
    ((show Nat.size (4+72) ≤ 7 by decide).trans (Nat.le_add_left ..))

theorem meter_le {l i f p G : ℕ} (hn : n ≤ b) (hl : l ≤ n)
    (hi : i ≤ (Regime.logarithm n)^3) (hf : f.size ≤ addrBits b G) (hp : p.size ≤ b+8) :
    ForestArgs.meter (ForestArgs.emitArgs n l i f) p ≤ argBits b G := by
  have idx := hi.trans (Nat.pow_le_pow_left
    ((SpineBudget.logarithm_le n).trans (Nat.mul_le_mul_left 2 hn)) 3)
  simp only [ForestArgs.meter_eq,ForestArgs.emitArgs,argBits,Nat.pow_eq]
  omega

/-- Consequences of Request with the one cumulative cursor inequality.
The physical table, argument decoder and free register refer to the same state. -/
structure Active (x : Input m n) (d b g j : ℕ) (hj : j+1 < x.frames.length)
    (xs : Table) (u : State) : Prop where
  widths : Ports b g.size u.mem
  limit : free u.mem ≤ x.firstFree + n*g
  pc : u.pc.size ≤ b+8
  child_eq : child u.mem = xs
  supported : Supported x d (j+1) hj xs
  count : (u.mem 168).toNat = xs.length
  rows : (u.mem 168).toNat ≤ rowLimit n d
  rank : childRank u.mem = x.frames[j+1].remaining
  fit : base u.mem + xs.length * childRank u.mem ≤ free u.mem
  args : ∀ split cap f, SpineBudget.Emission n d
    (x.frames[j]'(Nat.lt_of_succ_lt hj)) x.frames[j+1]
    (SpineRise.arguments u.mem split cap f)
  meter : ∀ split cap, ForestArgs.meter
    (SpineRise.arguments u.mem split cap (free u.mem)) u.pc ≤ argBits b g.size
  frontier : ∀ split cap, (SpineRise.arguments u.mem split cap (free u.mem)).frontier ≤
    free u.mem + rowLimit n d * residual n d

theorem active (c : Conditions x entry d b) (r : Request x P entry unit j hj xs u)
    (le : free u.mem ≤ x.firstFree + n*g) : Active x d b g j hj xs u := by
  obtain ⟨eq,sup,count,rows,rank,fit⟩ := incoming c.start c.allowed r
  rw [eq] at sup
  have ps := ports c.start c.bounds c.fields r.current r.bank sup le
  have pc : u.pc.size ≤ b+8 := by rw [r.location]; exact slot_le c
  have a := emission c.start.variance c.allowed hj (free u.mem)
  refine ⟨ps,le,pc,eq,sup,count,rows,rank,fit,?_,?_,?_⟩
  · intro split cap f
    rw [r.parent.args]
    exact emission c.start.variance c.allowed hj f
  · intro split cap
    rw [r.parent.args]
    exact meter_le c.bounds.rank (Nat.sub_le ..) a.index.2 (ps.addresses _ le_rfl) pc
  · intro split cap
    rw [r.parent.args,ForestArgs.Args.frontier]
    exact Nat.add_le_add_left (Nat.mul_le_mul a.slots_le a.saved) _

/-- Includes even the last address reserved by all raw slots, before filtering. -/
theorem Active.address {a split cap : ℕ} (h : Active x d b g j hj xs u)
    (hn : n ≤ b) (ha : a ≤ (SpineRise.arguments u.mem split cap (free u.mem)).frontier) :
    a.size ≤ addrBits b g.size + (11*b+11) + 1 := by
  have rows := (rowLimit_size n d).trans (show 10*n+11 ≤ 10*b+11 by omega)
  have tail := (Setup.size_self _).trans ((Nat.sub_le n (16*d)).trans hn)
  have span : (rowLimit n d * residual n d).size ≤ 11*b+11 :=
    (ScalarBounds.size_mul rows tail).trans (by omega)
  exact (Nat.size_le_size (ha.trans (h.frontier split cap))).trans
    (ScalarBounds.size_add ((h.widths.addresses _ le_rfl).trans (Nat.le_add_right ..))
      (span.trans (Nat.le_add_left ..)))

/-- The slot prover may consume all these derived facts. No assumption on
a future request, a fresh scratch area or a second image is needed. -/
def Slot (x : Input m n) (P body : Program) (entry : State) (d b unit g : ℕ) : Prop :=
  ∀ j (hj : j+1 < x.frames.length) xs u,
    Request x P entry unit j hj xs u → 265 ≤ base u.mem →
    Active x d b g j hj xs u → At P u.pc (body.map (relocate u.pc)) →
    ∃ μ, Stage P u unit (x.emit j hj xs)
      (fun ys v => Returned body entry.pc u ys v ∧ 265 ≤ base v.mem ∧
        free v.mem ≤ free u.mem + g) μ

theorem single (c : Conditions x entry d b) (step : Slot x P body entry d b unit g) :
    RiseSpace.Single x P body entry unit g := by
  intro i hi ys v req high le site
  exact step i hi ys v req high (active c req le) (by rw [req.location]; exact site)

#print axioms argBits
#print axioms meter_le
#print axioms active
#print axioms Active.address
#print axioms single
end CVPRelease.RisePrice
