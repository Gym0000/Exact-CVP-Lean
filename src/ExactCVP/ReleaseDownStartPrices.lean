import ExactCVP.ReleaseDownStartEndpoint

/-! # A single price trace across the transfer and spine boundary -/

namespace CVPRelease.DownStart

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)
open Spine (plan)
open SpineRAM (top)
open FlagImage (Local)

variable {m n a d g L j : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {entry mid z : State} {P : Program}

open LinftySVP.Algorithm (Instr)
open VarianceRAM (checked nextUses valid transferReg)
open GaussRAM (relocate)

private theorem relocated (pc : ℕ) (code : Program) :
    checked (code.map (relocate pc)) = checked code := by
  induction code with
  | nil => rfl
  | cons i tail ih =>
    have valid_eq : valid (relocate pc i) = valid i := by cases i <;> rfl
    have reg_eq : transferReg (relocate pc i) = transferReg i := by cases i <;> rfl
    have use_eq : nextUses (relocate pc i) (tail.map (relocate pc)) = nextUses i tail := by
      rw [nextUses,nextUses,reg_eq]
      cases transferReg i with
      | none => rfl
      | some r =>
        cases tail with
        | nil => rfl
        | cons op rest => cases op <;> rfl
    rw [List.map_cons,checked,checked,valid_eq,use_eq,ih]

theorem checked_image : checked (CenterRAM.image text) = true := by
  change checked (program 0) = true
  rw [image,SpineRAM.program,CenterRAM.image_at]
  apply WindowStep.checked_concat rfl
  rw [relocated,SpineRAM.checked]

def wordBound (a d n F L : ℕ) :=
  2*(max (setupWidth a d n F) (SpineRAM.dataBound n F) + SpineRAM.address a d n L + 2)+1

theorem window_high (hd : 279 ≤ d) (a : ℕ) (C : Cache n) (p : Fraction) :
    (window a d C p).hi = (SpineRAM.workspace a d C p).hi := by
  have bound : top d (n+1) ≤ (SpineRAM.workspace a d C p).hi := SpineRAM.dest_room ..
  exact max_eq_right (show 258 ≤ (SpineRAM.workspace a d C p).hi by unfold top at bound;omega)

theorem word_le (hd : 279 ≤ d) (a L : ℕ) (C : Cache n) (p : Fraction) :
    2*((window a d C p).env 0).width+1 ≤ wordBound a d n (inputBits C p) L := by
  have addr : addressBits (SpineRAM.workspace a d C p).hi ≤ SpineRAM.address a d n L :=
    (Nat.size_le_size (le_max_left _ L)).trans (SpineRAM.address_le ..)
  have le : (window a d C p).width ≤
      max (setupWidth a d n (inputBits C p)) (SpineRAM.dataBound n (inputBits C p)) :=
    max_le_max le_rfl (SpineRAM.data_le ..)
  simp only [Window.env,Nat.max_zero,window_high hd]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add le addr) 2)) 1

/-- Exact prefix clock sums, price bounds for all operands (including jumps
and indirect transfers), and actual write targets at the original entry PC. -/
theorem Placed.prices (h : Placed X y D g a d sq s p P entry mid z L) :
    let C := cache D X y
    let F := inputBits C p
    SpineRAM.Metered P entry z (fuel sq s C p) (SpineRAM.address a d n L)
      (wordBound a d n F L) (writes d (plan sq s n).length) := by
  intro C F
  let W := window a d C p
  have high := h.input.layout.high
  have hi : W.hi = (SpineRAM.workspace a d C p).hi := window_high high ..
  have room : (lowered text).size ≤ W.hi := by
    rw [text_size,hi]
    exact le_trans (by decide : 239 ≤ 256) (SpineRAM.room ..).le
  have data := PickScan.local_prefix checked_image h.trace.steps h.start.start h.site
  have same : (W.env (lowered text).size).width = (W.env 0).width := by
    simp [Window.env,max_eq_left room]
  change VarianceRAM.LocalPrefix P entry.pc (entry.pc+(lowered text).size)
    entry _ W.hi (W.env (lowered text).size).width at data
  rw [same,text_size,← h.next] at data
  have big : W.hi < 2^SpineRAM.address a d n L := by
    rw [hi]
    exact (le_max_left _ L).trans_lt (Nat.size_le.mp (SpineRAM.address_le ..))
  have pre := (h.start.checked.exactRun h.start.len).steps
  have tests := (SpineRAM.Tests.direct pre rfl rfl).seq pre
    (h.down.proof.tests h.down.layout.high L)
  have limit : entry.pc+239 ≤ L := by
    have lim := h.down.limit
    rwa [h.start.next] at lim
  have guards := tests P entry rfl h.start.start h.site limit
  refine SpineRAM.metered data h.path h.stores ?_ big (word_le high a L C p)
  intro i lt e he on op get r target eq
  obtain ⟨addr,w⟩ := guards i lt e he on op get r target eq
  exact ⟨addr,w.trans (by unfold SpineRAM.wordBound wordBound F C;omega)⟩

#print axioms checked_image
#print axioms wordBound
#print axioms Placed.prices
end CVPRelease.DownStart
