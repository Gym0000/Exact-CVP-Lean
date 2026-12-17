import ExactCVP.ReleaseHotSetupSuffix

/-! # Uniform log-cost bound, independent of host length and tape contents -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open ScalarBounds (size_add size_mul)

/-- Address growth is logarithmic even for the last cell of the second cache. -/
theorem cursor_size (F m n : ℕ) :
    (finish F m n).size ≤ F.size + m.size + 2*n.size + 15 := by
  have rect := size_mul (le_refl m.size) (le_refl n.size)
  have q : (m*n+m).size ≤ m.size+n.size+1 := size_add rect (Nat.le_add_right ..)
  have square := size_mul (le_refl n.size) (le_refl n.size)
  have three := size_mul (by decide : Nat.size 3 ≤ 2) (le_refl n.size)
  have row : (n*n+3*n).size ≤ 2*n.size+2+1 :=
    size_add (square.trans (by omega)) (three.trans (by omega))
  have cache := size_mul (by decide : Nat.size 2 ≤ 2)
    (size_add row ((by decide : Nat.size 1 ≤ 1).trans (by omega)))
  have r := size_mul (by decide : Nat.size 9 ≤ 4) q
  have a := size_mul (by decide : Nat.size 2 ≤ 2) (le_refl n.size)
  have b := size_mul (by decide : Nat.size 4 ≤ 3) (le_refl m.size)
  let D := F.size+m.size+2*n.size
  have h : (F+2*n).size ≤ D+3+1 := size_add (by unfold D; omega) (a.trans (by unfold D; omega))
  have i := size_add h (b.trans (by unfold D; omega))
  have j : (F+2*n+4*m+9*(m*n+m)).size ≤ D+6+1 :=
    size_add (i.trans (by omega)) (r.trans (by unfold D; omega))
  have k := size_add j ((by decide : Nat.size 4 ≤ 3).trans (by omega))
  rw [finish_eq]
  exact size_add (k.trans (by unfold D; omega)) (cache.trans (by omega))

def addresses (F m n pc : ℕ) := F.size + pc.size + m.size + 2*n.size + 16

theorem address_bound (F m n pc : ℕ) :
    addressBits (max (finish F m n) (pc+820)) ≤ addresses F m n pc := by
  have l := cursor_size F m n
  have r : (pc+820).size ≤ pc.size+10+1 :=
    size_add (by omega) ((by decide : Nat.size 820 ≤ 10).trans (by omega))
  change Nat.size (max (finish F m n) (pc+820)) ≤ _
  unfold addresses
  rcases le_total (finish F m n) (pc+820) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

def unitCost (F m n b pc : ℕ) := TapeRAM.unitPrice (width m n b) (addresses F m n pc)
def price (c : Bool) (F m n b pc : ℕ) := unitCost F m n b pc * ticks c m n b

theorem unit_le {L pc : ℕ} (le : L ≤ pc+820) (F m n b : ℕ) :
    (window F m n b).unit L ≤ unitCost F m n b pc :=
  TapeRAM.unitPrice_mono ((Nat.size_le_size (max_le_max le_rfl le)).trans (address_bound F m n pc))

theorem ticks_le (c : Bool) (F m n b pc : ℕ) : ticks c m n b ≤ price c F m n b pc :=
  Nat.le_mul_of_pos_left _ (by unfold unitCost TapeRAM.unitPrice; omega)

theorem ticks_eq (c : Bool) (m n b : ℕ) :
    ticks c m n b = 44 + WarmClear.sampledTicks m n b + extraTicks c m n := by
  unfold ticks tailTicks WarmClear.sampledTicks
  omega

/-- An expression using only sums, products, and a square in the dimensions,
input bit count and address widths. -/
def polynomial (c : Bool) (m n b A : ℕ) :=
  let l := m*n + m
  let w := (n+1)*(b+2)+1
  let d := (l+1)*w
  let g := d + (n+1)*(n+1) + (n+1)*(m+2*d) + 1
  let warm := 2 + (8*n+8 + (m*(78+16*n+12*((1+n*(b+2)+1)+w))+3)) +
    (13*n+122*l+145)
  let gram := 16*((n+1)*m) + n*(n+1)*(23*m+17) + 2*n*(10*m+24) +
    2*(n*n*(10*m+13) + n*(10*m+25)) + 95
  (1+3*A+(w+d+3*g+A+3)^2) * (44+warm+(if c then gram else 0))

theorem price_eq (c : Bool) (F m n b pc : ℕ) :
    price c F m n b pc = polynomial c m n b (addresses F m n pc) := by
  rw [price, ticks_eq, WarmClear.sampled_ticks, extraTicks, WarmClear.Caches.both_rate]
  simp only [unitCost, TapeRAM.unitPrice, width, GramActual.field, WarmClear.width,
    WarmTargets.width_eq, polynomial]

theorem price_bound (c : Bool) (F m n b pc : ℕ) :
    price c F m n b pc ≤ polynomial c m n b (F.size + pc.size + m + 2*n + 16) := by
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [price_eq]
  unfold polynomial
  exact Nat.mul_le_mul_right _ (TapeRAM.unitPrice_mono (by unfold addresses; omega))

/-- The same physical tape output is obtained in the shortest host containing
the call. Its clock therefore has no dependence on the caller's suffix. -/
theorem tape_time {F m n b pc : ℕ} {a : State} (atPC : a.pc = pc+33)
    (hi : 265 ≤ F) (args : TapeRAM.Args a.mem F n) (live : a.halted = false) (w : Tape n) :
    (TapeRAM.tapeOut a w).time ≤ a.time + unitCost F m n b pc * TapeRAM.tapeTicks n := by
  let Q := List.replicate a.pc (FasterSVP.RAM.Instr.halt) ++ image TapeRAM.tapeText a.pc
  have here : At Q a.pc (image TapeRAM.tapeText a.pc) := by
    intro i _
    simp [Q, List.getElem?_append_right
      (show (List.replicate a.pc FasterSVP.RAM.Instr.halt).length ≤ a.pc+i by simp)]
  have len : Q.length ≤ pc+820 := by
    rw [show Q.length = a.pc+15 by
      unfold Q
      rw [List.length_append,
        List.length_replicate, image, LinftySVP.Algorithm.Structured.fragment_length, TapeRAM.tape_size]]
    omega
  have draw := TapeRAM.tape_run (by omega) (tape_top F m n b) args live here
  exact (draw.call.time w).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (unit_le len F m n b)) _)

#print axioms polynomial
#print axioms price_eq
#print axioms price_bound
#print axioms tape_time
end CVPRelease.HotSetup
