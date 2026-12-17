import ExactCVP.ReleaseCorrBatchMemory

/-!
# Uniform parameters for a single linked image

Only the proof uses this record. The code depends on its placement alone.
The two copy directions use the same word budget, derived from the maximum
root and move width and the displacement of at most cap moves.
-/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (bits)
open LinftySVP.Layered.Main (Window ctl)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPBase.Distance.Rows (Layout)
open Spec (Coeff Basis)
open Correction (Ready count)
open CVP.FixedMoves (walk correct)

structure Params (m n : ℕ) where
  B : Basis m n
  t : Fin m → ℚ
  us : List (Coeff n)
  l : Layout
  base : ℕ
  cp : ℕ
  up : ℕ
  cap : ℕ
  N : ℕ
  v : ℕ
  entry : ℕ

namespace Params
variable {m n : ℕ} (d : Params m n)

abbrev site := d.entry + 7
abbrev callPC := d.site + 13
abbrev limit := d.entry + 173

abbrev resident := Resident d.B d.t d.us d.l d.base d.cp d.up d.cap
abbrev ready (x : Coeff n) := Ready d.B d.t x d.us d.l d.base d.cp d.up
abbrev result (x : Coeff n) := (correct d.B d.t d.us d.cap x).1
abbrev survivors (xs : List (Coeff n)) := CVP.NearTable.survivors d.B d.t d.us xs d.cap
abbrev terminal (x : Coeff n) := walk d.B d.t d.us x d.cap

theorem survivors_cons (x : Coeff n) (xs : List (Coeff n)) :
    d.survivors (x::xs) = (d.result x).toList ++ d.survivors xs := by
  simp only [survivors, CVP.NearTable.survivors, List.filterMap_cons, result]
  cases (correct d.B d.t d.us d.cap x).1 <;> rfl

abbrev cells := Correction.extent m n (count d.us) d.l d.cp d.up
abbrev g := (Spec.cvpBits d.B d.t).length
abbrev addr := Correction.addressLength d.callPC m n (count d.us) d.l d.cp d.up

def window : Window := ⟨258, d.cells, max d.N.size (d.v + (2*d.cap+1).size), by decide⟩

abbrev unit := d.window.unit d.limit
abbrev callSteps := Correction.scans m n (count d.us) d.cap + 12
abbrev callPrice := Correction.price (Correction.width m n d.cap d.g d.v d.addr)
abbrev callTime := Correction.timeBound m n (count d.us) d.cap d.g d.v d.addr

/-- A bound on operands actually fetched, including indirect loads.
Use one local segment's payment, independently of the number of roots. -/
def operandBound := max (4*d.callPrice) (d.unit * (8*n+14))

def bodySteps := loadTicks n + d.callSteps + emitTicks n
def bodyTime := d.unit * loadTicks n + d.callTime + d.unit * emitTicks n

def loopSteps (k : ℕ) := k*(d.bodySteps + 2) + 2
def loopTime (k : ℕ) := k*(d.bodyTime + 2*d.unit) + 2*d.unit

def steps := 5 + d.loopSteps d.N
def time := d.unit * 5 + d.loopTime d.N

theorem cost_eq :
    d.steps = 7 + d.N*(d.callSteps + (16*n+22)) ∧
    d.time = 7*d.unit + d.N*(d.callTime + (16*n+22)*d.unit) := by
  unfold steps time loopSteps loopTime bodySteps bodyTime loadTicks emitTicks copyTicks
  constructor <;> ring

theorem linear :
    d.time ≤ (d.N+1)*(d.callTime + (16*n+22)*d.unit) := by
  rw [d.cost_eq.2, Nat.succ_mul d.N, Nat.add_comm (7*d.unit)]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right d.unit (show 7 ≤ 16*n+22 by omega)).trans
    (Nat.le_add_left ..)) _

theorem window_end : d.cp+n ≤ d.window.hi := by
  change _ ≤ Correction.extent _ _ _ _ _ _
  unfold Correction.extent
  omega

theorem window_rows {k : ℕ} (hk : k ≤ d.N) : k.size ≤ d.window.width :=
  (Nat.size_le_size hk).trans (le_max_left ..)

theorem window_root : d.v ≤ d.window.width :=
  (Nat.le_add_right ..).trans (le_max_right ..)

theorem window_terminal {x : Coeff n} (hx : ∀ i, bits (x i) ≤ d.v)
    (hu : ∀ y ∈ d.us, ∀ i, bits (y i) ≤ d.v) (i : Fin n) :
    bits (d.terminal x i) ≤ d.window.width :=
  (terminal_bits hx hu i).trans (le_max_right ..)

abbrev arena := CorrFrame.footprint d.base (count d.us) n d.l.coeff d.cp

/-- A suffix can only write at and above its own output cursor.
The unused output capacity is outside even the prefix write set. -/
def footprint (q len : ℕ) := d.arena ∪ (rg 103 10 ∪ {ctl}) ∪ rg q len

theorem mem_footprint {q len i : ℕ} : i ∈ d.footprint q len ↔
    (i ∈ d.arena ∨ ((103 ≤ i ∧ i < 113) ∨ i = 256)) ∨ (q ≤ i ∧ i < q+len) := by
  simp only [footprint, Finset.mem_union, mem_rg, Finset.mem_singleton]
  rfl

theorem init_subset (q len : ℕ) : initSet ⊆ d.footprint q len := by
  intro i hi
  rw [initSet, mem_rg] at hi
  rw [mem_footprint]
  omega

theorem load_subset (q len : ℕ) : loadSet d.cp n ⊆ d.footprint q len := by
  intro i hi
  rw [mem_loadSet] at hi
  rw [mem_footprint, arena, CorrFrame.footprint, Finset.mem_insert, CorrFrame.mem_body]
  omega

theorem call_subset (q len : ℕ) : d.arena ⊆ d.footprint q len :=
  fun _ hi => d.mem_footprint.mpr (.inl (.inl hi))

theorem emit_subset (q len : ℕ) : emitSet q len ⊆ d.footprint q len := by
  intro i hi
  rw [mem_emitSet] at hi
  rw [mem_footprint]
  omega

theorem subrange {p q a b : ℕ} (lo : p ≤ q) (hi : q+a ≤ p+b) :
    d.footprint q a ⊆ d.footprint p b := by
  intro i h
  rw [mem_footprint] at h ⊢
  exact h.imp_right (fun _ => by omega)

end Params
end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.Params.cost_eq
#print axioms CVPRelease.CorrBatch.Params.linear
