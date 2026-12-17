import ExactCVP.ReleaseColdCacheRun

/-! # Uniform polynomial cost with binary placement and frontier arguments -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
variable {f m n p q w : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {x y z a b : State}

theorem ticks_eq (m n : ℕ) :
    ticks m n = RawCache.ticks m n + 13*(m*n+m) + 32 := by
  simp only [ticks, packTicks, RawCache.ticks, WarmClear.scan_ticks, Nat.mul_comm n m]
  omega

theorem twice_ticks (m n : ℕ) :
    2*ticks m n = 43*(n*(n+1)*(m+1)) + 36*(n*(m+2)) + 16*m + 26*(m*n+m) + 170 := by
  rw [ticks_eq]
  have := RawCache.tick_rate m n
  omega

def tickBound (m n : ℕ) := RawCache.tickBound m n + 13*(m*n+m) + 32

theorem ticks_le (m n : ℕ) : ticks m n ≤ tickBound m n := by
  rw [ticks_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (RawCache.ticks_le m n) _) _

def pointerBound (m n F : ℕ) := F + 2*m + 4*n + 10
def addressBound (m n F C : ℕ) := pointerBound m n F + C + 9
def wordBound (m n w F C : ℕ) := 3*GramActual.field m n w + addressBound m n F C + 2
def priceBound (m n w F C : ℕ) := 1 + 3*addressBound m n F C + (wordBound m n w F C + 1)^2
def cost (m n w F C : ℕ) := priceBound m n w F C * tickBound m n
def extraSpace (m n w F C : ℕ) := 2 * cost m n w F C

theorem finish_bits (f m n : ℕ) : (finish f m n).size ≤ pointerBound m n f.size := by
  have le : residual f m n ≤ RawCache.dest f m n := Nat.le_add_right ..
  have b := (Nat.size_le_size le).trans (RawCache.dest_bits ..)
  exact (RawCache.dest_bits (residual f m n) m n).trans (by unfold pointerBound; omega)

theorem addr_le (f m n pc : ℕ) :
    addressBits (max (finish f m n) (pc+239)) ≤ addressBound m n f.size pc.size := by
  have code : (pc+239).size ≤ pc.size+8+1 :=
    ScalarBounds.size_add (by omega) ((by decide : Nat.size 239 ≤ 8).trans (by omega))
  unfold addressBound
  exact GridFilter.addr_max ((finish_bits f m n).trans (by omega)) (code.trans (by omega))

theorem unit_le (f m n w pc : ℕ) :
    let W := window f m n w
    (W.env (pc+239)).width ≤ wordBound m n w f.size pc.size ∧
      W.unit (pc+239) ≤ priceBound m n w f.size pc.size := by
  intro W
  have addr : addressBits (max W.hi (pc+239)) ≤ addressBound m n f.size pc.size :=
    addr_le f m n pc
  have env : (W.env (pc+239)).width ≤ wordBound m n w f.size pc.size :=
    Nat.add_le_add_right (Nat.add_le_add_left addr W.width) 2
  exact ⟨env, Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right env 1) 2)⟩

theorem cost_mono {M W F C u v : ℕ} (hm : m ≤ M) (hw : w ≤ W) (hf : u ≤ F) (hc : v ≤ C) :
    cost m n w u v ≤ cost M n W F C := by
  simp only [cost, priceBound, wordBound, addressBound, pointerBound, GramActual.field,
    tickBound, RawCache.tickBound]
  gcongr

theorem ticks_cost (m n w F C : ℕ) : ticks m n ≤ cost m n w F C :=
  (ticks_le ..).trans (Nat.le_mul_of_pos_left _ (by unfold priceBound; omega))

/-- No assumption about the clocks or scratch contents. The bound on
address bits uses the actual PC and the end of this allocation. -/
theorem polynomial (r : CacheRAM.Charged (window f m n w) P x y text 239 (ticks m n)
    (writes f m n) (Output p q f B t x.mem)) :
    PrefixBounds P x (ticks m n) (finish f m n) (wordBound m n w f.size x.pc.size) ∧
      y.time ≤ x.time + cost m n w f.size x.pc.size := by
  obtain ⟨env, unit⟩ := unit_le f m n w x.pc
  exact ⟨r.bounds.mono le_rfl env,
    r.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul unit (ticks_le m n)) _)⟩

theorem prefix_safe {T : ℕ} (r : CacheRAM.Charged (window f m n w) P x y text 239 (ticks m n)
    (writes f m n) (Output p q f B t x.mem)) (paid : y.time ≤ x.time + T) :
    TapeRAM.PrefixSafe P x (ticks m n) T (writes f m n) := by
  intro j hj v hv
  obtain ⟨live, fr⟩ := r.caller _ hj _ hv
  obtain ⟨u, hu, later⟩ := LinftySVP.Algorithm.run_support_extend P x v hj hv
  rw [r.deterministic, PMF.mem_support_pure_iff] at hu
  subst u
  have time := (FasterSVP.RAM.run_time_mono _ _ _ _ later).trans paid
  have growth := TapeRAM.run_growth hv
  have peak : TapeRAM.baseline v ≤ TapeRAM.baseline x + 2*T := by omega
  exact ⟨live, fr, time, (le_max_left ..).trans peak, (le_max_right ..).trans peak⟩

#print axioms cost
#print axioms extraSpace
#print axioms twice_ticks
#print axioms finish_bits
#print axioms cost_mono
#print axioms polynomial
#print axioms prefix_safe
end CVPRelease.ColdCache
