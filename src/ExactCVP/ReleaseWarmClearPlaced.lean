import ExactCVP.ReleaseWarmClearRead

/-!
# Relocation, real instruction bills and logarithmic resources

The address term covers the one-past-last data address and the relocated
exit PC. The bill records each fetched instruction and its actual cost.
The uniform envelope is valid even for a caller with a stale peak counter.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm (space)
open WarmTargets (Bases)
open ScalarBounds (size_add size_mul)

def cost (m n b A : ℕ) := (1 + 3*A + (width m n b + A + 3)^2) * ticks m n

theorem cost_eq (m n b A : ℕ) :
    cost m n b A =
      (1 + 3*A + ((m*n+m+1)*((n+1)*(b+2)+1) + A + 3)^2) *
        (13*n + 122*(m*n+m) + 145) := by
  rw [cost, width, WarmTargets.width_eq, ticks_eq]

def addresses (f m n pc : ℕ) := f.size + m.size + n.size + pc.size + 12

theorem address_bound (f m n pc : ℕ) :
    addressBits (max (limit f m n) (pc+293)) ≤ addresses f m n pc := by
  have rect := size_mul (le_refl m.size) (le_refl n.size)
  have count : (m*n+m).size ≤ m.size+n.size+1 :=
    size_add rect (Nat.le_add_right ..)
  have times := size_mul (by decide : Nat.size 8 ≤ 4) count
  have start : (f+n).size ≤ f.size+n.size+1 :=
    size_add (Nat.le_add_right ..) (Nat.le_add_left ..)
  have old : (f+n+8*(m*n+m)).size ≤ f.size+m.size+n.size+5+1 :=
    size_add (start.trans (by omega)) (times.trans (by omega))
  have l : (limit f m n).size ≤ addresses f m n pc := by
    rw [limit_eq, addresses]
    exact size_add (old.trans (by omega)) ((by decide : Nat.size 2 ≤ 2).trans (by omega))
  have r : (pc+293).size ≤ addresses f m n pc := by
    unfold addresses
    exact size_add (by omega) ((by decide : Nat.size 293 ≤ 9).trans (by omega))
  rcases le_total (limit f m n) (pc+293) with le | le
  · rw [max_eq_right le]; exact r
  · rw [max_eq_left le]; exact l

variable {W : Window} {P : Program} {x y u : State} {d : Bases} {f m n b j : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

structure Placed (d : Bases) (f b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Fin n → Bool) (P : Program) (x y : State) : Prop extends
    CacheRAM.Charged (window f m n b) P x y text 293 (ticks m n) (footprint f m n)
      (Result d f b B t w) where
  bill : DenomRAM.Billed P x y (ticks m n)

theorem placed (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w x.mem) (matrix : ∀ i j, WarmTargets.Fits b (B i j))
    (height : x.mem 209 = (m : ℤ)) (free : x.mem 213 = (f : ℤ))
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ y, Placed d f b B t w P x y := by
  obtain ⟨_, path, out⟩ := warm_clear_exact place alloc h matrix height free
  obtain ⟨y, returned⟩ := CacheRAM.charge path out text_size live here
  exact ⟨y, returned, QueryRAM.billed path clean live here returned.deterministic returned.live⟩

namespace Placed

variable (h : Placed d f b B t w P x y)
include h

theorem resume (fuel : ℕ) : run P (ticks m n + fuel) x = run P fuel y := by
  rw [LinftySVP.Algorithm.run_add, h.deterministic, PMF.pure_bind]

theorem price :
    y.time ≤ x.time + cost m n b (addressBits (max (limit f m n) (x.pc+293))) :=
  h.cost

theorem polynomial :
    let A := addresses f m n x.pc
    PrefixBounds P x (ticks m n) (limit f m n) (width m n b + A + 2) ∧
    y.time ≤ x.time + cost m n b A := by
  intro A
  have le := address_bound f m n x.pc
  refine ⟨h.bounds.mono le_rfl (Nat.add_le_add_right (Nat.add_le_add_left le _) _),
    h.price.trans ?_⟩
  unfold cost
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (TapeRAM.unitPrice_mono le)) _

theorem temporary :
    WarmTargets.WriteWidths P x (ticks m n) (cost m n b (addresses f m n x.pc)) :=
  WarmTargets.WriteWidths.of_run h.deterministic h.polynomial.2

theorem prefix_safe :
    TapeRAM.PrefixSafe P x (ticks m n) (cost m n b (addresses f m n x.pc)) (footprint f m n) := by
  intro i hi v hv
  have clock := (QueryRAM.prefix_word h.deterministic h.polynomial.2 hi hv 0).1
  have growth := TapeRAM.run_growth hv
  have peak : TapeRAM.baseline v ≤ TapeRAM.baseline x + 2*cost m n b (addresses f m n x.pc) :=
    by omega
  exact ⟨(h.caller _ hi _ hv).1, (h.caller _ hi _ hv).2, clock,
    (le_max_left ..).trans peak, (le_max_right ..).trans peak⟩

/-- Prefixes retain the full warm result, every previously allocated high
word, and all memory at or above the returned cursor. -/
theorem preserved (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (initial : WarmTargets.Result d b B t w x.mem)
    (hj : j ≤ ticks m n) (hu : u ∈ (run P j x).support) :
    WarmTargets.Result d b B t w u.mem ∧
    (∀ i, 257 < i → i < f → u.mem i = x.mem i) ∧
    (∀ i, limit f m n ≤ i → u.mem i = x.mem i) := by
  have fr := (h.caller j hj u hu).2
  have high := place.tape.low
  have top := place.tape.high
  have le : f ≤ limit f m n := by rw [limit_eq]; omega
  exact ⟨keep_warm place alloc fr initial, keep_before fr,
    fun i hi => keep_after fr i (by omega) hi⟩

end Placed

#print axioms cost
#print axioms cost_eq
#print axioms placed
#print axioms Placed.polynomial
#print axioms Placed.prefix_safe
#print axioms Placed.preserved

end CVPRelease.WarmClear
