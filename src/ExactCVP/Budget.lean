import ExactCVP.Finish
import ExactCVP.Width
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R
open Pilot.Width

variable {u n k : ℕ}

def window (u n b : ℕ) : Window :=
  ⟨258,ceiling u n b,16 + (ceiling u n b).size,by decide⟩

def volume (u n k b r : ℕ) := (u+r+1)*(n+1)*(k+1)*(b+1)
def ticks (u n k b r : ℕ) := 1000000 * volume u n k b r
def rate (u n b r L : ℕ) := 1000000001 * (65+L.size)^2 * (u+r) * (scale u n b)^5

structure Good (u k : ℕ) : Prop where
  pos : 0 < u
  binary : k = Nat.log 2 u

theorem Good.buckets (g : Good u k) : 2^k ≤ u := by
  rw [g.binary]
  exact Nat.pow_log_le_self 2 g.pos.ne'

theorem Good.key_width (g : Good u k) : k < u.size := Nat.lt_size.mpr g.buckets

theorem Good.key_lt (g : Good u k) : k < u := by
  rw [g.binary]
  exact Nat.log_lt_self _ g.pos.ne'

theorem Good.id_width (g : Good u k) : u < 2^(k+1) := by
  rw [g.binary]
  exact Nat.lt_pow_succ_log_self (by decide) u

theorem Good.count_width (g : Good u k) : u*u < 2^(2*(k+1)) := by
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt g.id_width g.id_width

theorem volume_measures (u n k b r : ℕ) :
    (u+r+1)*(n+1)*(k+1) + (u+n+k+b+1) + (r+1)*(k+1) ≤ 3*volume u n k b r := by
  unfold volume
  ring_nf
  omega

theorem fill_room (u n b : ℕ) :
    5000 + 64*u + 64*n + 64*b + 256*(u*u+1) +
      64*(u*n) + 64*((u*u+1)*(u+2)) + 128*(u*u+1)*(n+1) ≤ 1000000 * (u+1)^3 * (n+1)^2 * (b+1)^2 := by
  ring_nf
  omega

namespace Input
variable (I : Input u n k)

abbrev win := window u n I.q.length
def baseTicks := ticks u n k I.q.length I.emitted
def observe := ticks u n k I.q.length (min (u*u) I.Q) + 1
def bound (L : ℕ) := rate u n I.q.length I.emitted L

theorem address_fit (g : Good u k) :
    512 + I.out + 2*u*u + I.Q + n + I.q.length ≤ I.win.hi := by
  have hk := g.key_lt
  have c := g.buckets
  have hq : I.Q < 2 ^ I.q.length := pack_length _
  have hkn := Nat.mul_le_mul_right n hk.le
  change _ ≤ ceiling u n I.q.length
  unfold out j h r l xp ap
  rw [ep_eq]
  have h := fill_room u n I.q.length
  unfold ceiling
  rw [Nat.mul_assoc 2 u]
  omega

theorem export_fit (g : Good u k) :
    1000 + I.out + 10*(u*u+1)*(k+2) ≤ I.win.hi := by
  have hk := g.key_lt
  have c := g.buckets
  have hkn := Nat.mul_le_mul_right n hk.le
  have hku := Nat.mul_le_mul_left (u*u+1) (Nat.add_le_add_right hk.le 2)
  change _ ≤ ceiling u n I.q.length
  unfold out j h r l xp ap
  rw [ep_eq, Nat.mul_assoc 10]
  have h := fill_room u n I.q.length
  unfold ceiling
  have pw : (0:ℤ) ≤ ((2^I.q.length:ℕ):ℤ) := Int.natCast_nonneg _
  omega

theorem wire_len (g : Good u k) :
    I.wire.length ≤ 1024*(u+1)*(n+1)*(I.q.length+1) := by
  have hk := g.key_lt
  have hn := Nat.mul_le_mul_right n hk.le
  have hl := I.wire_length
  unfold l xp ap at hl
  rw [ep_eq] at hl
  ring_nf
  omega

theorem paid_input (g : Good u k) :
    (I.wire.length+1)*(I.wire.length.size+3) ≤ 1000000*u*(scale u n I.q.length)^3 :=
  le_trans (Nat.mul_le_mul_left _ (by omega : I.wire.length.size+3 ≤ 2*I.wire.length.size+4))
    (input_pay u n _ _ g.pos (I.wire_len g))

theorem observe_ok : I.baseTicks+1 ≤ I.observe := by
  have hr : I.emitted ≤ min (u*u) I.Q :=
    le_min I.emitted_le (by unfold emitted; split <;> omega)
  unfold baseTicks observe ticks volume
  gcongr

theorem wide : 16 + addressBits I.win.hi ≤ I.win.width := le_rfl
end Input

theorem unit_price (u n b L : ℕ) :
    (window u n b).unit L ≤ 500*((ceiling u n b).size + L.size + 1)^2 := by
  have m : (max (ceiling u n b) L).size ≤ (ceiling u n b).size + L.size := by
    rcases max_choice (ceiling u n b) L with h|h <;> rw [h] <;> omega
  change 1 + 3*(max (ceiling u n b) L).size +
    (16 + (ceiling u n b).size + (max (ceiling u n b) L).size + 2 + 1)^2 ≤ _
  generalize (max (ceiling u n b) L).size = x at m ⊢
  generalize (ceiling u n b).size = y at m ⊢
  generalize L.size = z at m ⊢
  calc
    _ ≤ 1 + 3*(y+z) + (16+y+(y+z)+2+1)^2 := by gcongr
    _ ≤ 500*(y+z+1)^2 := by ring_nf; omega

theorem charge (g : Good u k) (b r L : ℕ) :
    (window u n b).unit L * ticks u n k b r + 1 ≤ rate u n b r L := by
  have hold : (u+r+1)*(n+1)*(k+1)*(b+1) ≤ (u+r+1)*(n+1)*(u.size+1)*(b+1) := by
    have := g.key_width
    gcongr
  have a := absorb u n b r L.size g.pos
  have price := unit_price u n b L
  have pos : 0 < (65+L.size)^2*(u+r)*(scale u n b)^5 := by
    have := g.pos
    unfold scale
    positivity
  unfold ticks volume rate
  apply (Nat.add_le_add_right (Nat.mul_le_mul price (Nat.mul_le_mul_left 1000000 hold)) 1).trans
  generalize (ceiling u n b).size + L.size + 1 = D at a ⊢
  have t := Nat.mul_le_mul_left 500000000 a
  calc
    _ = 500000000 * ((u+r+1)*(n+1)*(u.size+1)*(b+1)*D^2) + 1 := by ring
    _ ≤ 500000000 * (2*(65+L.size)^2 * (u+r) * (scale u n b)^5) +
        (65+L.size)^2*(u+r)*(scale u n b)^5 := Nat.add_le_add t pos
    _ = _ := by ring
end Pilot.R
