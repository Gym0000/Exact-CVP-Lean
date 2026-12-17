import ExactCVP.ReleaseFinishRateAddress

/-!
# Paying the physical price

A single scalar x can majorize each dimension and each width separately.
The polynomial uses only addition and multiplication. In particular x need
not dominate any numerical address, list count, cutoff or correction cap.
-/
namespace CVPRelease.FinishRate

open CorrSpace (Plan)
open Spec (Basis Coeff cvpBits)
open LinftySVP.Algorithm (bits)
open CVP.ResidentPack (coeffWidth)

variable {m n x pc a d : ℕ} {p : Plan} {A : Basis m n} {t : Fin m → ℚ}
  {us raw : List (Coeff n)} {b q : ℤ}

def address (x : ℕ) := 50*x + 80

def word (x : ℕ) :=
  16*(address x+1) + 3*(Correction.clearedBits x x x + (x+address x) + 2)

def stepPrice (x : ℕ) := 28 + 3*word x + (word x+1)*(word x+1)

def copyWork (x : ℕ) := 45 + 8*(x*x + x + x)

def cleanWork (x : ℕ) := 228 + 52*x + x*(10*x+17)

/-- Degree at most eight in the common input bound. -/
def unit (x : ℕ) :=
  (copyWork x + 2 + CorrPass.work x x + cleanWork x) * stepPrice x

def count (R K cap : ℕ) := (R+1)*(K+1)*(cap+1)

def budget (R K cap x : ℕ) := count R K cap * unit x

theorem unit_mono : Monotone unit := by
  intro i j h
  unfold unit copyWork CorrPass.work cleanWork stepPrice word address Correction.clearedBits
  gcongr

theorem budget_mono {R K cap R' K' cap' x' : ℕ}
    (hr : R ≤ R') (hk : K ≤ K') (hc : cap ≤ cap') (hx : x ≤ x') :
    budget R K cap x ≤ budget R' K' cap' x' :=
  Nat.mul_le_mul (by unfold count; gcongr) (unit_mono hx)

/-- Incoming dimensions, widths and list counters. The four old table
pointers do not even need bounds for this version of the inequality. -/
structure Small (p : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d : ℕ) (b q : ℤ) (pc x : ℕ) : Prop where
  rows : m ≤ x
  cols : n ≤ x
  wire : (cvpBits A t).length ≤ x
  coords : CorrBatch.inputWidth raw us ≤ x
  roots : raw.length.size ≤ x
  moves : us.length.size ≤ x
  cursor : p.free.size ≤ x
  cap : p.cap.size ≤ x
  allowance : a.size ≤ x
  depth : d.size ≤ x
  num : b.natAbs.size ≤ x
  den : q.natAbs.size ≤ x
  site : pc.size ≤ x

theorem cleared_le {g : ℕ} (hm : m ≤ x) (hn : n ≤ x) (hg : g ≤ x) :
    Correction.clearedBits m n g ≤ Correction.clearedBits x x x := by
  unfold Correction.clearedBits
  gcongr

theorem step_le {w e : ℕ} (hw : w ≤ address x) (he : e ≤ address x) :
    ParityKeys.priceFor w e ≤ stepPrice x := by
  have large : 2*address x + 3 ≤ word x := by unfold word address; omega
  unfold ParityKeys.priceFor stepPrice
  apply Nat.add_le_add (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)

namespace Small

variable (h : Small p A t us raw a d b q pc x)
include h

theorem space : CorrSpace.addressBudget p m n us.length raw.length pc ≤ 14*x + 17 := by
  have hm := (size_self m).trans h.rows
  have hn := (size_self n).trans h.cols
  have := h.roots
  have := h.moves
  have := h.cursor
  have := h.site
  unfold CorrSpace.addressBudget
  omega

theorem stop : (p.stop m n us.length raw.length).size ≤ 14*x + 17 :=
  (Nat.size_le_size (le_max_left ..)).trans ((CorrSpace.address_le ..).trans h.space)

theorem pointers :
    CorrPass.pointerBits (p.config m n us.length raw.length) m n raw.length (pc+68) ≤
      address x := by
  have hstop := h.stop
  have order := p.order m n us.length raw.length
  have mx := (Nat.size_le_size (show p.x n us.length raw.length ≤
    p.stop m n us.length raw.length by omega)).trans hstop
  have ty := (Nat.size_le_size (show p.y m n us.length raw.length ≤
    p.stop m n us.length raw.length by omega)).trans hstop
  have mv := (Nat.size_le_size (show p.table m n us.length raw.length ≤
    p.stop m n us.length raw.length by omega)).trans hstop
  have hm := (size_self m).trans h.rows
  have hn := (size_self n).trans h.cols
  have := h.roots
  have := h.site
  have := h.cap
  have := size_add pc 68
  have : (68:ℕ).size = 7 := rfl
  simp only [CorrPass.pointerBits, Plan.config, address]
  omega

theorem space_price :
    CorrSpace.wireBudget p A t us raw.length pc ≤ (us.length+1)*(copyWork x*stepPrice x) := by
  have hm := h.rows
  have hn := h.cols
  have hc := cleared_le hm hn h.wire
  have ha := h.space
  have hv : coeffWidth 0 us ≤ x :=
    Correction.coeff_le (fun _ => Nat.zero_le _) (CorrBatch.inputWidth_le.mp h.coords).2
  have := h.cap
  have := h.roots
  unfold CorrSpace.wireBudget CorrSpace.budget CorrSpace.polynomial
  rw [Nat.mul_comm _ (us.length+1), Nat.mul_comm (copyWork x), sq]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul _ (by unfold copyWork; gcongr)
  have hw : Correction.clearedBits m n (cvpBits A t).length + coeffWidth 0 us +
      p.cap.size + raw.length.size + CorrSpace.addressBudget p m n us.length raw.length pc + 3
      ≤ word x + 1 := by unfold word address; omega
  unfold stepPrice
  apply Nat.add_le_add _ (Nat.mul_le_mul hw hw)
  unfold word address
  omega

theorem backup_price :
    (ScheduleRAM.budget 2 (p.stop m n us.length raw.length).size).time ≤ 2*stepPrice x := by
  have hs := h.stop
  have hw : (p.stop m n us.length raw.length).size + 12 ≤ word x+1 := by
    unfold word address
    omega
  change (28 + Nat.pow _ 2)*2 ≤ _
  rw [Nat.mul_comm _ 2, Nat.pow_eq, sq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul hw hw))

theorem pass_price :
    CorrPass.budget (p.config m n us.length raw.length) A t us raw (pc+68) ≤
      count raw.length us.length p.cap * (CorrPass.work x x * stepPrice x) := by
  have hm := h.rows
  have hn := h.cols
  have hc := cleared_le hm hn h.wire
  have ha := h.pointers
  have hv := h.coords
  have hw : CorrPass.wordWidth m n (cvpBits A t).length (CorrBatch.inputWidth raw us)
      (CorrPass.pointerBits (p.config m n us.length raw.length) m n raw.length (pc+68))
      ≤ word x := by
    unfold CorrPass.wordWidth word
    gcongr
  unfold CorrPass.budget CorrPass.poly CorrPass.price Correction.price stepPrice
  rw [sq]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (by unfold CorrPass.work; gcongr)
  gcongr
  exact Nat.le_of_lt (by decide)

theorem clean_width :
    CleanSetup.width (ListReturn.layout p A t us raw a d b q) raw.length m n
      (ListReturn.digits A t raw us p.cap) ≤ address x := by
  have hn := (size_self n).trans h.cols
  have hm := (size_self m).trans h.rows
  have hd : ListReturn.digits A t raw us p.cap ≤ 2*x+1 := by
    have := CorrPass.displacement_size p.cap
    have := h.cap
    have := h.wire
    have := h.coords
    unfold ListReturn.digits ScoreRAM.wireWidth
    omega
  have he := (Twice.denominator_bits A t).trans h.wire
  have := h.roots
  have := h.allowance
  have := h.depth
  have := h.num
  have := h.den
  simp only [CleanSetup.width, CleanSetup.gateWidth, ScoreRAM.scoreWidth, ScoreRAM.dotWidth,
    ListReturn.layout, Int.natAbs_natCast, address]
  omega

theorem clean_address :
    CleanSetup.addressBudget (ListReturn.layout p A t us raw a d b q) raw.length m n (pc+683)
      ≤ address x := by
  have hn := (size_self n).trans h.cols
  have hm := (size_self m).trans h.rows
  have := h.cols
  have := h.stop
  have := h.roots
  have := h.site
  have := size_add pc 683
  have : (683:ℕ).size = 10 := rfl
  simp only [CleanSetup.addressBudget, ListReturn.layout, address]
  omega

theorem clean_price :
    CleanSetup.timeBound (ListReturn.layout p A t us raw a d b q) raw.length m n
      (ListReturn.digits A t raw us p.cap) (pc+683) ≤
      (raw.length+1)*(cleanWork x*stepPrice x) := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul _ (step_le h.clean_width h.clean_address)
  have hm := h.rows
  have hn := h.cols
  have := h.roots
  have : m*(10*n+17) ≤ x*(10*x+17) := by gcongr
  unfold CleanSetup.rate CleanSetup.limitTicks CleanSetup.setupTicks Represent.rate cleanWork
  omega

/-- All four terms of the imported physical price, including the backup
at the computed frontier and the shifted PCs of both later phases. -/
theorem price :
    ListReturn.price p A t us raw a d b q pc ≤ budget raw.length us.length p.cap x := by
  let C := count raw.length us.length p.cap
  have hr : raw.length+1 ≤ C := (Nat.le_mul_of_pos_right _ (Nat.succ_pos us.length)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hk : us.length+1 ≤ C := (Nat.le_mul_of_pos_left _ (Nat.succ_pos raw.length)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hb : 2*stepPrice x ≤ C*(2*stepPrice x) :=
    Nat.le_mul_of_pos_left _ ((Nat.succ_pos _).trans_le hr)
  unfold ListReturn.price CorrectionLoop.price budget unit
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add C, Nat.mul_add C, Nat.mul_add C]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (h.space_price.trans (Nat.mul_le_mul_right _ hk)) (h.backup_price.trans hb)) h.pass_price)
    (h.clean_price.trans (Nat.mul_le_mul_right _ hr))

end Small

#print axioms unit
#print axioms budget
#print axioms budget_mono
#print axioms Small.price

end CVPRelease.FinishRate
