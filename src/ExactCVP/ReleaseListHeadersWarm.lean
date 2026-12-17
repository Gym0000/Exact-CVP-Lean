import ExactCVP.ReleaseListHeadersPublish

/-! # Both warm adapters from the cached trial exit -/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program bits)
open Spec (Basis Coeff)
open TapeRAM (Tape)
open HotSetup (Ready finish)
open CanonRows (nextFree)
open WarmClear (scoreBase gramBase scaleAt afterSide)
open CVPBase.Distance (denominator)
open RSA.RAM.Lib (WordsAt)

/-- Dynamic words at a warm call. These may be installed after hot setup. -/
structure Call where
  F : ℕ
  K : ℕ
  split : ℕ
  a : ℕ
  x : ℕ
  y : ℕ
  b : ℤ
  q : ℤ

def Side.args (side : Side) (p f m n : ℕ) (c : Call) : Args :=
  ⟨c.F, p, nextFree p m n, c.K, c.split, c.a, c.x, c.y, c.b, c.q,
    side.base f m n, side.cache f m n⟩

structure Scalars (c : Call) (s : Memory) : Prop where
  free : s 212 = (c.F : ℤ)
  count : s 105 = (c.K : ℤ)
  split : s 120 = (c.split : ℤ)
  exponent : s 123 = (c.a : ℤ)
  x : s 152 = (c.x : ℤ)
  y : s 153 = (c.y : ℤ)
  b : s 154 = c.b
  q : s 155 = c.q
  positive : 0 < c.x ∧ 0 < c.y ∧ 0 < c.q
  clean : Guest.Clean c.F s

variable {m n p f b : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
  {x z y u : State} {s : Memory} {side : Side} {c : Call} {P : Program}

theorem warm_ports (r : Ready true x p f b B t w z) (desc : Descriptors side z.mem s)
    (call : Scalars c s) : Ports side.variant m n (side.args p f m n c) s := by
  obtain ⟨base, cache⟩ := selected_ptr side r
  refine ⟨call.free, desc.rows.trans r.result.ports.rows, desc.cols.trans r.result.ports.cols,
    desc.wire.trans r.result.ports.base, desc.moves.trans r.result.movement, ?_, ?_, ?_,
    call.x, call.y, call.b, call.q, desc.cache.trans cache, desc.base.trans base⟩
  · cases side <;> exact call.count
  · cases side <;> exact call.split
  · cases side <;> exact call.exponent

theorem warm_input (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem s) (desc : Descriptors side z.mem s) (call : Scalars c s) :
    Input side.variant m n (side.args p f m n c) (side.view f B t w) s ∧
    Resident (side.args p f m n c) (side.view f B t w) B t (side.query B t w) s := by
  have bank := retained_bank side r hp old
  have top := old.frontier r hp call.clean
  have first := (HotSetup.order f m n).1.trans ((HotSetup.order f m n).2.1.trans (HotSetup.order f m n).2.2)
  have low := r.again.high
  obtain ⟨start, sep, endp⟩ := side.bounds f m n
  have lt : scaleAt (side.base f m n) m n < c.F :=
    sep.trans ((Nat.le_add_right ..).trans (endp.trans top))
  have src : Warm m n (side.args p f m n c) (side.view f B t w) s :=
    ⟨show 257 ≤ side.base f m n by omega, lt, bank.cleared.product.2.1, rfl⟩
  have bounds : 257 ≤ scoreBase (side.base f m n) m n ∧
      257 ≤ gramBase (side.base f m n) m n ∧ 257 ≤ side.cache f m n := by
    unfold afterSide scaleAt gramBase scoreBase at sep
    unfold gramBase scoreBase
    omega
  refine ⟨⟨warm_ports r desc call, ?_, show 265 ≤ c.F by omega⟩,
    ⟨show 257 ≤ p by omega, bounds.1, Nat.le_trans bounds.1 (Nat.le_add_right ..),
     bounds.2.1, bounds.2.2, old.wire r hp, rfl, bank.cleared.scoring.1,
     bank.cleared.scoring.2, bank.cleared.packed, bank.gram.materialized⟩⟩
  cases side <;> exact src

/-- Provenance refers to the selected input descriptor and the actual
indirect read, separately from the shared basis pointer in 180. -/
structure OwnScale (side : Side) (B : Basis m n) (t : Fin m → ℚ) (w : Tape n)
    (s u : Memory) : Prop where
  original : u 180 = s 239
  basis : WordsAt u (s 239).toNat (Spec.basisFields B)
  effective : u 23 = (scaleAt (s (slots side.variant).base.val).toNat m n : ℤ)
  load : u 163 = s (u 23).toNat
  score : u 185 = u 163
  actual : u 163 = (denominator B (side.query B t w) : ℤ)
  positive : 0 < u 163
  ownCache : u 188 = s (slots side.variant).cache.val
  cacheScale : u (CacheRAM.denominator (u 188).toNat n) = u 163

theorem own_scale (ports : Ports side.variant m n (side.args p f m n c) s)
    {v : Memory} (h : Header m n (side.args p f m n c) (side.view f B t w) v)
    (src : Loaded side.variant m n (side.args p f m n c) s v)
    (data : Readback B t (side.query B t w) v) : OwnScale side B t w s v := by
  have wire := h.wire.trans ports.wire.symm
  have load : v 23 = (scaleAt (side.base f m n) m n : ℤ) ∧ v 163 = s (v 23).toNat := by
    cases side <;> exact src
  refine ⟨wire, by rw [← wire]; exact data.fields, ?_, load.2, data.cached.2.2.2.symm,
    data.scale, data.positive, h.cache.trans ports.cache.symm, data.cached.2.2.1⟩
  rw [ports.base, Int.toNat_natCast]
  exact load.1

structure WarmExit (side : Side) (p f b : ℕ) (c : Call) (B : Basis m n)
    (t : Fin m → ℚ) (w : Tape n) (P : Program) (u y : State) : Prop extends
    Delivered side.variant m n (side.args p f m n c) (side.view f B t w) B t
      (side.query B t w) P u y where
  own : OwnScale side B t w u.mem y.mem
  bank : Bank side f b B t w y.mem
  room : finish f m n ≤ c.F
  hot : prefixRows y.mem n = GridArgs.hotRows n u.mem

/-- Arbitrary allocation gaps and arbitrary incoming clock, peak, and PC.
The sole numerical fact about the original layout, p ≤ f, follows from
either HotSetup.Entry or the original movement table. -/
theorem warm (r : Ready true x p f b B t w z) (hp : p ≤ f)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors side z.mem u.mem)
    (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, WarmExit side p f b c B t w P u y := by
  obtain ⟨input, data⟩ := warm_input r hp old desc call
  have mh : 257 ≤ nextFree p m n := by
    have := r.again.high
    rw [CanonRows.next_eq]
    omega
  have valid : Valid side.variant (side.args p f m n c) :=
    ⟨call.positive.1, call.positive.2.1, call.positive.2.2, by cases side <;> simp [Side.variant]⟩
  obtain ⟨y, out⟩ := deliver input data mh valid call.clean live site
  have kept : Retained (finish f m n) z.mem y.mem :=
    fun i l h => (out.kept.high i (by omega)).trans (old i l h)
  refine ⟨y, out, own_scale input.ports out.header out.loaded out.published.data,
    retained_bank side r hp kept, old.frontier r hp call.clean, ?_⟩
  rw [out.moves, GridArgs.hotRows, desc.moves, r.result.movement, call.count,
    Int.toNat_natCast, Int.toNat_natCast]
  rfl

theorem WarmExit.locations (h : WarmExit side p f b c B t w P u y) :
    let q := (u.mem (slots side.variant).base.val).toNat
    y.mem 181 = (scoreBase q m n : ℤ) ∧
    y.mem 182 = ((scoreBase q m n + m*n : ℕ) : ℤ) ∧
    y.mem 162 = (gramBase q m n : ℤ) ∧
    y.mem 23 = (scaleAt q m n : ℤ) ∧
    y.mem 163 = u.mem (scaleAt q m n) ∧ y.mem 185 = u.mem (scaleAt q m n) := by
  intro q
  have addr := h.own.effective
  have base : q = side.base f m n := by
    have raw : y.mem 23 = (scaleAt (side.base f m n) m n : ℤ) := by
      have load := h.loaded
      cases side <;> exact load.1
    have eq := Int.natCast_inj.mp (addr.symm.trans raw)
    unfold scaleAt gramBase scoreBase at eq
    exact Nat.add_right_cancel (Nat.add_right_cancel (Nat.add_right_cancel eq))
  have load : y.mem 163 = u.mem (scaleAt q m n) := by
    rw [h.own.load, addr, Int.toNat_natCast]
  exact ⟨by rw [base]; exact h.header.matrix, by rw [base]; exact h.header.target,
    by rw [base]; exact h.header.columns, addr, load, h.own.score.trans load⟩

#print axioms warm_ports
#print axioms warm_input
#print axioms own_scale
#print axioms warm
#print axioms WarmExit.locations
end CVPRelease.ListHeaders
