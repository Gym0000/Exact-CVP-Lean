import ExactCVP.ReleaseRoundRateRun

/-!
# Exact metering from the four returning numerical ports

Registers 132 and 115 are the occurrence counts, 125 is the copy count,
and 212 is the initial frontier. Neither formula needs the final cursor.
-/
namespace CVPRelease.RoundRate

open LinftySVP.Algorithm (Memory State Program)
open CVP.Parameters (Schedule Cost HasRate Fits alpha beta gamma)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open RoundImage (Core Branches)
open TrialFold (Fees)

variable {m n L X Y x y N d : ℕ} {b : Branches} {pc D H : ℕ} {g : Fees}
    {r : Core m n} {v : Memory} {c : Schedule} {p : Limits} {ρ δ : ℝ}

/-- The four word values suffice to price the stream actually read from
memory. The first sum uses growth allowances. The second uses time fees. -/
theorem meter (out : TurnTable.Result X x Y y N d v) (g : Fees)
    (b : Branches) (pc w m n D H : ℕ) :
    let floor := (v 212).toNat
    let a := (v 132).toNat
    let e := (v 115).toNat
    let k := (v 125).toNat
    let rs := TurnTable.read v
    let top := frontier floor a e k g
    let f := feesAt b pc top.size w m n D H
    top = floor + (rs.map (TrialFold.fee g)).sum ∧
    exactPrice b pc floor a e k g w m n D H =
      27 + ((rs.map (TrialFold.fee f)).sum + f.done) := by
  intro floor a e k rs top f
  have left : a = x := by simp only [a, out.args.cold, Int.toNat_natCast]
  have right : e = y := by simp only [e, out.args.hot, Int.toNat_natCast]
  have copies : k = N := by simp only [k, out.args.copies, Int.toNat_natCast]
  have read : rs = TurnTable.requests X a Y e k := by rw [left,right,copies]; exact out.read_eq
  rw [read]
  constructor
  · apply congrArg (floor + ·)
    apply Nat.add_right_cancel (m := g.done)
    rw [TrialFold.prices, TrialFold.bill]
    simp only [Nat.mul_assoc]
  · rw [TrialFold.prices, exactPrice, ShortBits.width_eq]
    simp only [total, TrialFold.bill, f, top, Nat.mul_assoc]

theorem from_ports (out : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y
    r.refs.ys.length r.refs.N d r.source) (free : r.source 212 = (r.floor : ℤ))
    (b : Branches) (pc D H : ℕ) :
    let v := r.source
    let x := (v 132).toNat
    let y := (v 115).toNat
    let N := (v 125).toNat
    let floor := (v 212).toNat
    (reserve r).top = frontier floor x y N r.growth ∧
    RoundImage.costAll (reserve r) b pc D H =
      exactPrice b pc floor x y N r.growth r.width m n D H := by
  simp only [free, out.args.cold, out.args.hot, out.args.copies, Int.toNat_natCast]
  exact ⟨endpoint r, exactPrice_eq r b pc D H⟩

/-- The same quantity specializes to the committed replay without
assuming that any body can yet be called. -/
theorem ready_meter {A : Basis m n} {t : Fin m → ℚ} {z : Greedy.Tapes n}
    {us : List (Coeff n)} {s : State} (h : TrialTable.Ready c A t z us s)
    (Z : Program) (T : ℕ → ℕ) (w : ℕ) (g : Fees) (b : Branches) (pc D H : ℕ) :
    let q := reserve (tableCore c A t z s Z T w g)
    let x := (s.mem 132).toNat
    let y := (s.mem 115).toNat
    let N := (s.mem 125).toNat
    let floor := (s.mem 212).toNat
    N = TrialTable.copies c n ∧
    q.top = frontier floor x y N g ∧
    RoundImage.costAll q b pc D H = exactPrice b pc floor x y N g w m n D H :=
  ⟨h.image.arrays.values.2.2, from_ports (r := tableCore c A t z s Z T w g)
    h.image.out (table_layout h).2.2.2 b pc D H⟩

section Order
variable {F F' x' y' N' w w' m' n' D' H' : ℕ} {g' : Fees}

/-- No comparison of the two unused growth close fees is needed. -/
theorem frontier_mono (hf : F ≤ F') (hx : x ≤ x') (hy : y ≤ y') (hk : N ≤ N')
    (hd : g.direct ≤ g'.direct) (hh : g.trial ≤ g'.trial) (hz : g.fallback ≤ g'.fallback) :
    frontier F x y N g ≤ frontier F' x' y' N' g' :=
  Nat.add_le_add hf (Nat.add_le_add (Nat.mul_le_mul hx hd)
    (Nat.add_le_add hz (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hk) hh)))

/-- At fixed code and placement, increasing any count, allowance or
initial address cannot decrease the exact endpoint price. -/
theorem exactPrice_mono (hf : F ≤ F') (hx : x ≤ x') (hy : y ≤ y') (hk : N ≤ N')
    (hd : g.direct ≤ g'.direct) (hh : g.trial ≤ g'.trial) (hz : g.fallback ≤ g'.fallback)
    (hw : w ≤ w') (hm : m ≤ m') (hn : n ≤ n') (du : D ≤ D') (hv : H ≤ H') :
    exactPrice b pc F x y N g w m n D H ≤ exactPrice b pc F' x' y' N' g' w' m' n' D' H' := by
  have top := Nat.size_le_size (frontier_mono hf hx hy hk hd hh hz)
  simp only [exactPrice, ShortBits.width_eq]
  exact total_mono (fees_mono top hw hm hn du hv) hx (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hk)

end Order

/-- Rates of the exact quantities for any indexed selection of cores.
The row count and the allocation choices can vary across both indices. -/
theorem exact_rates {M : Cost} (R : ∀ n L, Core (M n L) n) (b : Branches) (pc : ℕ)
    (fit : Fits c ρ δ) (rates : Rates c p) (counts : ∀ n L, Counts c (R n L) L)
    (size : ∀ n L, Sized p (R n L) L) :
    HasRate (fun n L => (reserve (R n L)).top.size) 0 ∧
    HasRate (fun n L => RoundImage.costAll (reserve (R n L)) b pc 0 0) (beta c) ∧
    HasRate (fun n L => RoundImage.costAll (reserve (R n L)) b pc
      (p.direct n L) (p.trial n L)) (1-alpha c) := by
  have paid (n L : ℕ) := prices (counts n L) (size n L) b pc
    (le_refl (p.direct n L)) (le_refl (p.trial n L))
  exact ⟨(topBits_rate fit rates).mono fun n L => (paid n L).top,
    (overhead_rate fit rates b pc).mono fun n L => (paid n L).control,
    (price_rate fit rates b pc).mono fun n L => (paid n L).time⟩

/-- A numerical majorant with any known exponent gives an admissible
size bound. None of these exponents is compared to the schedule. -/
theorem independent_growth {D H V F A B Z : Cost} {u v f a e z : ℝ}
    (hd : HasRate D u) (ld : u ≤ 1-alpha c) (hh : HasRate H v) (lh : v ≤ 1-gamma c)
    (hw : HasRate V 0) (hf : HasRate F f) (ha : HasRate A a)
    (hb : HasRate B e) (hz : HasRate Z z) :
    Rates c ⟨D,H,V,fun n L => ShortBits.width (F n L),fun n L => ShortBits.width (A n L),
      fun n L => ShortBits.width (B n L),fun n L => ShortBits.width (Z n L)⟩ :=
  Rates.of_le hd ld hh lh hw (width_rate hf) (width_rate ha) (width_rate hb) (width_rate hz)

end CVPRelease.RoundRate
