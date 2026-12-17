import ExactCVP.ReleaseSpineBudgetPrefix

/-!
# Adding the original rank forest

The rank transport below is the same split equation as in the public
general-rank driver. A request retains the sampled history alongside its
raw roots. Erasing it recovers exactly the raw marginal.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement edges confidence joint History Rows Table read rank top)
open ForestCost (total)
open RecPlan (fair)
open ForestArgs (Args)

variable {p n m d a : ℕ}

theorem split_of_allowed {A : Spec.Basis p n} {q : ℚ} (ok : GridSolve.allowed A d q = true) :
    15*d+(n-15*d) = n :=
  Nat.add_sub_of_le (by have := (filter_cut ok).2.1; omega)

/-- Apply the original forest once to a supplied, already sampled child.
The equality transports the whole continuation at once. -/
def root {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M) (eq : 15*d+m = n)
    (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (a : ℕ) (child : Table) : M (Rows n) := by
  subst n
  exact Forest.forest A t q bits (15*d+m) a (ForestInput.count (15*d+m) 4)
    (read (rank A q) child)

/-- The complete backward experiment followed by the public raw list call. -/
def request {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (a : ℕ)
    (back : List (Frame n)) : M (History × Rows n) :=
  joint bits A t (confidence n) back >>= fun h =>
    Prod.mk h <$> root bits eq A t q a (top h)

variable {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {back : List (Frame n)} {h : History} {zs : Rows n}

theorem raw_eq (law : Agreement A t q (confidence n) back) (eq : 15*d+m = n) (a : ℕ) :
    ForestInput.raw A t q fair d a 4 =
      (joint fair A t (confidence n) back).bind fun h => root fair eq A t q a (top h) := by
  subst n
  exact SpineLaw.list_call A t q back law a

theorem request_laws (law : Agreement A t q (confidence n) back) (eq : 15*d+m = n) (a : ℕ) :
    let μ := request fair eq A t q a back
    μ.map Prod.fst = joint fair A t (confidence n) back ∧
    μ.map Prod.snd = ForestInput.raw A t q fair d a 4 := by
  rw [raw_eq law eq]
  change (((joint fair A t (confidence n) back).bind fun h =>
    (root fair eq A t q a (top h)).map (Prod.mk h)).map Prod.fst = _) ∧ _
  constructor
  · rw [PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_pure _)
    apply congrArg (PMF.bind _)
    funext h
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  · change ((joint fair A t (confidence n) back).bind fun h =>
      (root fair eq A t q a (top h)).map (Prod.mk h)).map Prod.snd = _
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext h
    rw [PMF.map_comp]
    exact PMF.map_id _

theorem request_iff (eq : 15*d+m = n) :
    (h,zs) ∈ (request fair eq A t q a back).support ↔
      h ∈ (joint fair A t (confidence n) back).support ∧
      zs ∈ (root fair eq A t q a (top h)).support := by
  change (h,zs) ∈ ((joint fair A t (confidence n) back).bind fun old =>
    (root fair eq A t q a (top old)).map (Prod.mk old)).support ↔ _
  rw [PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨old,ho,hz⟩
    obtain ⟨z,localMem,e⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨ho,localMem⟩
  · exact fun ⟨ho,hz⟩ => ⟨h,ho,(PMF.mem_support_map_iff ..).mpr ⟨zs,hz,rfl⟩⟩

theorem raw_iff (law : Agreement A t q (confidence n) back) (eq : 15*d+m = n) :
    zs ∈ (ForestInput.raw A t q fair d a 4).support ↔
      ∃ h, (h,zs) ∈ (request fair eq A t q a back).support := by
  rw [raw_eq law eq, PMF.mem_support_bind_iff]
  exact exists_congr fun _ => (request_iff eq).symm

theorem raw_size (addr : ℕ) (mem : zs ∈ (ForestInput.raw A t q fair d a 4).support) :
    let x := original A q d a addr
    zs.length ≤ x.slots ∧ addr + (ForestArgs.rowWords zs).length ≤ x.frontier := by
  intro x
  have len : zs.length ≤ x.slots := by
    change zs.length ≤ ForestInput.count n 4 * 2^(a+19*d+4*Regime.pad n)
    rw [Regime.pad_eq]
    exact GeneralForest.length (d := d) (a := a) (R := ForestInput.count n 4) (b := 6) A t q mem
  rw [ForestArgs.rowWords_length]
  exact ⟨len, Nat.add_le_add_left (Nat.mul_le_mul_right n len) addr⟩

/-- One scan per shared child, including the one used by the list call.
The list roots are already charged through the per-tree cap. -/
def measure (base : Frame n → ℕ) (back : List (Frame n)) (x : Args) (h : History) :=
  auxVolume base back + volume x + scans h

/-- A closed integer envelope depending only on the public rank and split. -/
def budget (n d a : ℕ) :=
  recordLimit n d * 3 + listVolume n d a + (recordLimit n d + 1)

theorem measure_le (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true)
    (mem : h ∈ (joint fair A t (confidence n) back).support)
    (base : Frame n → ℕ) (addr a : ℕ) :
    measure base back (original A q d a addr) h ≤ budget n d a :=
  Nat.add_le_add (Nat.add_le_add (counts law ok base).volume (original_eq A q d a addr).2.2.2.le)
    (history law ok mem).rows

/-- Charge a different local function at every edge and every table.
The bounds are required only for occurrences on the current history. -/
theorem pay (law : Agreement A t q (confidence n) back) (ok : GridSolve.allowed A d q = true)
    (mem : h ∈ (joint fair A t (confidence n) back).support)
    (base : Frame n → ℕ) (addr a unit : ℕ) (aux : Edge n → ℕ) (main : ℕ)
    (scan : Table → ℕ)
    (ha : ∀ e ∈ edges back, aux e ≤ volume (emitted base e) * unit)
    (hm : main ≤ volume (original A q d a addr) * unit)
    (hs : ∀ z ∈ h, scan z ≤ z.length * unit) :
    total aux (edges back) + main + total scan h ≤ budget n d a * unit := by
  apply le_trans _ (Nat.mul_le_mul_right unit (measure_le law ok mem base addr a))
  rw [measure, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (ForestCost.total_factor ha) hm) (ForestCost.total_factor hs)

/-- Pointwise payment, including the actual list output. The implication
for validity is only needed by a caller launching the positive-rank text. -/
structure Ledger (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (d a : ℕ)
    (back : List (Frame n)) (h : History) (zs : Rows n) : Prop where
  filter : GridSolve.allowed A d q = true
  law : Agreement A t q (confidence n) back
  cut : 16*d ≤ (Projector.step A q n).cut.val
  saved : rank A q ≤ residual n d
  calls : ∀ base, Counts n d back base
  supported : h ∈ (joint fair A t (confidence n) back).support
  tables : HistoryBounds A t q (confidence n) d back h
  output : zs ∈ (ForestInput.raw A t q fair d a 4).support
  list : ∀ addr, let x := original A q d a addr
    (0 < n → x.Valid) ∧ zs.length ≤ x.slots ∧ addr + (ForestArgs.rowWords zs).length ≤ x.frontier
  total : ∀ base addr, measure base back (original A q d a addr) h ≤ budget n d a

theorem ledger (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true) {eq : 15*d+m = n}
    (mem : (h,zs) ∈ (request fair eq A t q a back).support) : Ledger A t q d a back h zs := by
  have jointMem := ((request_iff eq).mp mem).1
  have rawMem := (raw_iff law eq).mpr ⟨h,mem⟩
  exact ⟨ok,law,(filter_cut ok).1,(filter_cut ok).2.2,counts law ok,jointMem,
    history law ok jointMem,rawMem,fun addr => ⟨fun hn => original_valid hn ok,raw_size addr rawMem⟩,
    fun base addr => measure_le law ok jointMem base addr a⟩

end CVPRelease.SpineBudget
