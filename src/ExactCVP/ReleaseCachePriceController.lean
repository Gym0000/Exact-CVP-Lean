import ExactCVP.ReleaseCachePriceHot

/-!
# Reading the actual filtered arrays and the direct cache

The original change-of-basis multiplier lives in register 243. Reclearing
the replay would instead use the multiplier of the current canonical wire.
Only the former supplies the cache already resident at the trial gate.
-/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program)
open CVP.Parameters (Cost HasRate Schedule Fits cold hot)
open Spec (Basis Coeff cvpBits)
open SpineBudget (basis)
open Greedy (Tapes)
open InputBounds (W)
open GridSwitch (listAt upperBase)
open RSA.RAM.Lib (WordsAt)

variable {m n L b a d j F h : ℕ} {A B : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

/-- Every occurrence in a filtered array, using the physical pair at
that index. The result includes the unreduced representation. -/
structure Bank (L F : ℕ) (A : Basis m n) (d a : ℕ) (u : Memory) : Prop where
  high : 258 ≤ a
  endp : a + 2*(listAt A d).length ≤ F
  words : WordsAt u a (GridRAM.pack (listAt A d))
  read : ∀ i (hi : i < (listAt A d).length),
    let g := (listAt A d)[i]
    rawAt u (a+2*i) = GridFilter.fraction g ∧
    Seed (W L) (rawAt u (a+2*i)) (GridSolve.decode g) ∧
    GridSolve.decode g ∈ GridSolve.positions A d

theorem Bank.keep (h : Bank L F A d a u) (same : FlagBank.Before F u v)
    {G : ℕ} (le : F ≤ G) : Bank L G A d a v := by
  have low := h.high
  have top := h.endp
  refine ⟨low,top.trans le,?_,?_⟩
  · intro i
    have hi := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (same _ (by omega) (by omega)).trans (h.words i)
  · intro i hi
    have eq : rawAt v (a+2*i) = rawAt u (a+2*i) :=
      congrArg₂ PickScan.Fraction.mk (same _ (by omega) (by omega)) (same _ (by omega) (by omega))
    rw [eq]
    exact h.read i hi

/-- The exact direct instance at the returned pointers. -/
def Direct (b F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (u : Memory) : Prop :=
  Resident b F (u 244).toNat (u 210).toNat (GramRebase.current B t x n)
    (GramScale.rhs B t) (u 243) (basis B x) t u

/-- Both selector lists in the caller's actual registers, with no
assumption that either list is nonempty. -/
structure Banks (L F : ℕ) (c : Schedule) (A : Basis m n) (u : Memory) : Prop where
  lower : Bank L F A (cold c n) (u 131).toNat u
  upper : Bank L F A (CVP.Parameters.hot c n) (u 119).toNat u
  lowerCount : (u 132).toNat = (listAt A (cold c n)).length
  upperCount : (u 115).toNat = (listAt A (CVP.Parameters.hot c n)).length

theorem Banks.keep (h : Banks L F c A u) (same : FlagBank.Before F u v)
    (regs : ∀ i, 44 ≤ i → i < 200 → v i = u i) {G : ℕ} (le : F ≤ G) :
    Banks L G c A v := by
  constructor
  · rw [regs 131 (by decide) (by decide)]
    exact h.lower.keep same le
  · rw [regs 119 (by decide) (by decide)]
    exact h.upper.keep same le
  · rw [regs 132 (by decide) (by decide)]
    exact h.lowerCount
  · rw [regs 115 (by decide) (by decide)]
    exact h.upperCount

theorem stored_banks (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    {z : State} {H : ℕ} (src : GridSwitch.Stored c (basis B x) H j s z)
    (high : 258 ≤ j) :
    Banks (cvpBits B t).length (z.mem 212).toNat c (basis B x) z.mem := by
  have first : j + 2*(listAt (basis B x) (cold c n)).length = upperBase (basis B x) c j := rfl
  have last : upperBase (basis B x) c j + 2*(listAt (basis B x) (CVP.Parameters.hot c n)).length =
      GridSwitch.next (basis B x) c j := rfl
  rw [src.cursor,Int.toNat_natCast]
  constructor
  · rw [src.coldBase,Int.toNat_natCast]
    exact ⟨high,by omega,src.coldWords,fun _ hi => bank_seed full t x src.coldWords hi⟩
  · rw [src.hotBase,Int.toNat_natCast]
    exact ⟨by omega,last.le,src.hotWords,fun _ hi => bank_seed full t x src.hotWords hi⟩
  · rw [src.coldCount, Int.toNat_natCast]
  · rw [src.hotCount, Int.toNat_natCast]

/-- Common size for the direct and both shifted calls at the actual gate.
The width h may be the binary length of any enclosing program. -/
def gateSize (c : Schedule) (h : ℕ) : Cost := fun n L =>
  hotSize L (FilterPrice.pointers c n L) h

theorem gateSize_rate {ρ δ : ℝ} (fit : Fits c ρ δ) (h : ℕ) : HasRate (gateSize c h) 0 :=
  hotSize_rate (FilterPrice.pointers_rate fit) (LinkRate.const_rate h)

/-- Recover the original packed source, the actual shared cache, its
multiplier, and all the raw grid pairs after the two physical scans. -/
theorem direct (full : LinearIndependent ℚ B.col) (r : Positions.Ready c B t x us s) (h : ℕ) :
    let L := (cvpBits B t).length
    let F := (s.mem 212).toNat
    s.mem 243 = (Twice.inputDen B t : ℤ) ∧
    Direct (gateSize c h n L) F B t x s.mem ∧
    Banks L F c (basis B x) s.mem := by
  intro L F
  obtain ⟨v,d,ready,ptr,pass⟩ := r.previous
  obtain ⟨a,f,y,z,source,step,phys⟩ := ready.previous
  have eq : d = RawCache.dest f m n := Int.natCast_inj.mp
    (ptr.symm.trans ((phys.frame 212 (by decide)).trans step.pointer))
  have stop : a.cols + (n*m+m) ≤ f :=
    source.layout.matrix.trans ((Nat.le_add_right ..).trans
      (source.layout.transformation.trans (source.old.trans ((Nat.le_add_right ..).trans source.room))))
  have high : 265 ≤ a.cols := by
    have len := Wire.cvpBits_length_lower B t
    have before := source.layout.consumed
    unfold SafeStart.free SafeStart.F₀ SafeStart.a at before
    omega
  have base : f ≤ RawCache.base f m n := Nat.le_add_right ..
  have room : RawCache.base f m n + CacheRAM.cells n = d := eq.symm
  have first : 258 ≤ d := by omega
  have last : d ≤ F := by
    unfold F
    rw [pass.cursor,Int.toNat_natCast]
    exact (GridSwitch.nextBound ..).1
  have old : FlagBank.Before d z.mem s.mem := fun i lo hi =>
    (pass.stable _ (by omega)).trans (phys.unchanged i (by omega))
  have den : s.mem 243 = (Twice.inputDen B t : ℤ) :=
    (pass.stable 243 (by omega)).trans ((phys.frame 243 (by decide)).trans
      ((step.saved 243 (by unfold MoveBank.tracked; decide)).trans source.head.den))
  have cols : s.mem 244 = (a.cols : ℤ) :=
    (pass.stable 244 (by omega)).trans ((phys.frame 244 (by decide)).trans
      ((step.saved 244 (by unfold MoveBank.tracked; decide)).trans source.head.cols))
  have loc : s.mem 210 = (RawCache.base f m n : ℤ) :=
    pass.active.2.trans ((phys.frame 210 (by decide)).trans step.start)
  have front : F.size ≤ gateSize c h n L :=
    r.bound.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (allowance_le _ _ _).2.1)))
  refine ⟨den,?_,stored_banks full t pass first⟩
  rw [Direct,cols,loc,den,Int.toNat_natCast,Int.toNat_natCast]
  have src := (original_scale full t x n).widen
    ((stage_le L).trans (hotSize_le L (FilterPrice.pointers c n L) h).1)
  refine ⟨src,front,⟨high,by rw [Nat.succ_mul]; omega⟩,?_,by omega,by omega,?_⟩
  · exact FlagBank.packed source.packed source.layout.colsHigh stop
      (step.old.seq old (by omega))
  · exact SpineRAM.cache_keep step.cells (fun i lo hi => old i (by omega) (by omega))

#print axioms Bank.keep
#print axioms stored_banks
#print axioms gateSize_rate
#print axioms direct

end CVPRelease.CachePrice
