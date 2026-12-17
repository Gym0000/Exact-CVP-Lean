import ExactCVP.ReleaseListHeadersGrid

/-! # Binary resource bounds independent of the sampled query -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (State Program bits)
open Spec (Basis cvpBits)
open CVPBase.Distance (denominator)
open TapeRAM (Tape unitPrice)
open WarmClear (afterSide scoreBase gramBase scaleAt)
open WarmClear.Caches (mag)
open FlagImage (Local)

variable {m n p f b : ℕ} {a : Args} {d : View} {B : Basis m n} {t : Fin m → ℚ}
    {side : Side} {c : Call} {w : Tape n} {P : Program} {u y : State}

/-- Seven binary address widths cover the cursor, wire, movement base,
cache, raw base, target and columns. The sampled D uses the bit estimate
of HotSetup.Ready, which is common to both sides and every tape. -/
def warmWidth (m n b : ℕ) (c : Call) :=
  7*c.F.size + m.size + n.size + c.K.size + c.split.size + c.a.size +
    c.x.size + c.y.size + bits c.b + bits c.q + mag m n b

def warmPrice (m n b : ℕ) (c : Call) (pc : ℕ) :=
  unitPrice (warmWidth m n b c) (c.F.size + pc.size + 6) * 24

def directPrice (a : Args) (d : View) (B : Basis m n) (t : Fin m → ℚ) (pc : ℕ) :=
  unitPrice (copyWidth m n a + d.target.size + d.columns.size + (cvpBits B t).length)
    (a.F.size + pc.size + 6) * 24

theorem upper {v : Variant} {W pc : ℕ} (h : width m n a d ≤ W) :
    price v m n a d pc ≤ unitPrice W (a.F.size + pc.size + 6) * 24 := by
  apply le_trans (price_le ..)
  unfold budget unitPrice
  gcongr

theorem WarmExit.width_le (out : WarmExit side p f b c B t w P u y) (hp : p ≤ f) :
    width m n (side.args p f m n c) (side.view f B t w) ≤ warmWidth m n b c := by
  obtain ⟨lo, sep, top⟩ := side.bounds f m n
  have next := out.room
  have bound : CanonRows.nextFree p m n ≤ c.F := by
    rw [HotSetup.finish_eq] at next
    rw [CanonRows.next_eq, CanonRows.extra]
    omega
  unfold afterSide scaleAt gramBase scoreBase at sep
  have ps := Nat.size_le_size (show p ≤ c.F by omega)
  have ms := Nat.size_le_size bound
  have cs := Nat.size_le_size (show side.cache f m n ≤ c.F by omega)
  have bs := Nat.size_le_size (show side.base f m n ≤ c.F by omega)
  have ts := Nat.size_le_size (show scoreBase (side.base f m n) m n + m*n ≤ c.F by
    unfold scoreBase; omega)
  have gs := Nat.size_le_size (show gramBase (side.base f m n) m n ≤ c.F by
    unfold gramBase scoreBase; omega)
  have ds := out.bank.small
  simp only [width, copyWidth, Side.args, Side.view, shifted, warmWidth]
  omega

theorem WarmExit.uniform_price (out : WarmExit side p f b c B t w P u y) (hp : p ≤ f) :
    price side.variant m n (side.args p f m n c) (side.view f B t w) u.pc ≤
      warmPrice m n b c u.pc := upper (out.width_le hp)

theorem WarmExit.charged (out : WarmExit side p f b c B t w P u y) (hp : p ≤ f) :
    Local P u y (warmPrice m n b c u.pc) ∧
    TapeRAM.PrefixSafe P u 24 (warmPrice m n b c u.pc) (writes side.variant) := by
  have bound := out.uniform_price hp
  obtain ⟨k, le, eq⟩ := out.local_run.run
  refine ⟨⟨⟨k, le.trans bound, eq⟩, out.local_run.time.trans (Nat.add_le_add_left bound _),
    out.live⟩, ?_⟩
  rw [← side.duration]
  intro j hj z hz
  obtain ⟨live, fr, time, peak, space⟩ := out.prefix_safe j hj z hz
  exact ⟨live, fr, by omega, by omega, by omega⟩

theorem direct_price (h : Delivered .direct m n a d B t t P u y) :
    price .direct m n a d u.pc ≤ directPrice a d B t u.pc := by
  have eq : d.D = denominator B t :=
    Int.natCast_inj.mp (h.header.gramScale.symm.trans h.published.data.scale)
  apply upper
  rw [width, eq]
  exact Nat.add_le_add_left (Twice.denominator_bits B t) _

#print axioms upper
#print axioms WarmExit.width_le
#print axioms WarmExit.uniform_price
#print axioms WarmExit.charged
#print axioms direct_price
end CVPRelease.ListHeaders
