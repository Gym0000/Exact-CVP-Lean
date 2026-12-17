import ExactCVP.ReleasePopArraysProjection

/-! # Scalar widths before and after the reverse scan

Only binary lengths of the first cursor, the code address and the
per-call increment enter the bounds.
-/
namespace CVPRelease.PopArrays

open LinftySVP.Algorithm (Program State bits)
open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate rank_rate scale_rate)
open ListSpine (desc seed Descent)
open RootReturn (Data)
open RiseLoop (Request base free)
open SpineLaw (Table)
open GramScale (columns rhs)

/-- Includes the unreduced seed and the fourteen saved words. -/
def sourceWidth (n L b : ℕ) := InputBounds.W L + n + b + 5

/-- All original cache fields and the end of the descent record array. -/
def entryWidth (n L b : ℕ) :=
  CachePrice.fields (sourceWidth n L b) + CachePrice.cursorBits (sourceWidth n L b)

/-- The moving allocation cursor and the relocated auxiliary code. -/
def callWidth (n L b : ℕ) := entryWidth n L b + b + 21

/-- Price of reconstructing the current layer from the unsplit source. -/
def cacheFee (n L b : ℕ) := CachePrice.layerFee (callWidth n L b)

/-- Common bound for the suffix and its Gram cache, the post-cache frontier,
the published pair, the row count, the index and all child coefficients. -/
def W (n L b : ℕ) :=
  LayerPrice.expanded (LayerPrice.expanded (InputBounds.W L)) +
  CachePrice.cursorBits (callWidth n L b) + RisePrice.wordBits (entryWidth n L b) +
  (10*n+11) + Nat.pow (2*n) 3 + SpineBudget.coefficients n L

variable {B : Cost}

theorem sourceWidth_rate (hb : HasRate B 0) :
    HasRate (fun n L => sourceWidth n L (B n L)) 0 :=
  ((InputBounds.W_rate.add rank_rate).add hb).add (const_rate 5)

theorem entryWidth_rate (hb : HasRate B 0) :
    HasRate (fun n L => entryWidth n L (B n L)) 0 :=
  (CachePrice.fields_poly.rate (sourceWidth_rate hb)).add
    (CachePrice.cursorBits_poly.rate (sourceWidth_rate hb))

theorem callWidth_rate (hb : HasRate B 0) :
    HasRate (fun n L => callWidth n L (B n L)) 0 :=
  ((entryWidth_rate hb).add hb).add (const_rate 21)

theorem cacheFee_rate (hb : HasRate B 0) :
    HasRate (fun n L => cacheFee n L (B n L)) 0 :=
  CachePrice.layerFee_rate (callWidth_rate hb)

theorem W_rate (hb : HasRate B 0) : HasRate (fun n L => W n L (B n L)) 0 := by
  have layer := LayerPrice.expanded_rate (LayerPrice.expanded_rate InputBounds.W_rate)
  have front := CachePrice.cursorBits_poly.rate (callWidth_rate hb)
  have ports := RisePrice.wordBits_rate (entryWidth_rate hb)
  have count := (scale_rate 10 rank_rate).add (const_rate 11)
  have idx := SvcRate.pow_rate (scale_rate 2 rank_rate) 3
  exact ((((layer.add front).add ports).add count).add idx).add SpineBudget.coefficients_rate

variable {m n L b H g a i unit grow : ℕ} {D : Data m n} {P : Program} {s v u : State}
    {xs : Table} {hi : i+1 < (desc D H g a).frames.length}

theorem source_le (n L b : ℕ) : sourceWidth n L b ≤ entryWidth n L b :=
  (CachePrice.le_fields _).trans (Nat.le_add_right ..)

theorem entry_le (n L b : ℕ) : entryWidth n L b ≤ callWidth n L b := by
  unfold callWidth
  omega

theorem call_le (n L b : ℕ) : callWidth n L b ≤ W n L b := by
  unfold W CachePrice.cursorBits
  omega

/-- Both words of the original fraction occur literally in the saved descriptor. -/
theorem seed_fits (D : Data m n) : CachePrice.Raw D.width (seed D) := by
  constructor
  · exact D.word_fit (x := (D.x : ℤ)) (by simp [RootReturn.Data.words])
  · exact D.word_fit (x := (D.y : ℤ)) (by simp [RootReturn.Data.words])

theorem unsplit (cert : Original D L) :
    CachePrice.Canonical (sourceWidth n L b) D.A D.t :=
  CachePrice.canonical cert.input.independent
    (cert.input.target.length.trans (by unfold sourceWidth; omega))

/-- Establish the reverse controller prerequisites at the returned state. -/
theorem conditions (cert : Original D L) (down : Descent D H g a P s v)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (hp : v.pc.size ≤ b) :
    RisePrice.Conditions (desc D H g a) v D.d (entryWidth n L b) := by
  let x := desc D H g a
  have c := unsplit (b := b) cert
  have le := source_le n L b
  have small : b ≤ sourceWidth n L b := by unfold sourceWidth; omega
  have raw := (seed_fits D).mono (hd.trans small)
  have dest : (H+14).size ≤ sourceWidth n L b := by
    have sum : (H+14).size ≤ H.size + (14:ℕ).size + 1 := Clear.bits_add_le H 14
    have digits : (14:ℕ).size = 4 := by decide
    unfold sourceWidth
    omega
  have top : x.firstFree.size ≤ CachePrice.cursorBits (sourceWidth n L b) :=
    CachePrice.top_bits c.data.rank x.length.2 dest
  have ptr {p k : ℕ} (h : p+k ≤ H) : p.size ≤ entryWidth n L b :=
    (Nat.size_le_size ((Nat.le_add_right ..).trans h)).trans (hh.trans (small.trans le))
  refine ⟨down.original.start,RisePrice.cacheFor_of_prepare down.request.full rfl,?_,
    hp.trans (small.trans le),cert.allowed⟩
  exact ⟨c.data.rows.trans le,c.data.rank.trans le,ptr down.request.lay.stop,
    c.data.scale.trans le,ptr down.request.extent,top.trans (Nat.le_add_left ..),
    (c.inputBits raw).trans (Nat.le_add_right ..)⟩

/-- The actual request supplies both the supported child and the live addresses. -/
theorem active (cert : Original D L) (down : Descent D H g a P s v)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (hp : v.pc.size ≤ b)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (limit : free u.mem ≤ (desc D H g a).firstFree+n*grow) :
    RisePrice.Active (desc D H g a) D.d (entryWidth n L b) grow i hi xs u :=
  RisePrice.active (conditions cert down hd hh hp) req limit

/-- The nine spill words are allocated before the cache starts. -/
theorem cursor (act : RisePrice.Active (desc D H g a) D.d (entryWidth n L b) grow i hi xs u)
    (hg : grow.size ≤ b) : (free u.mem+9).size ≤ callWidth n L b := by
  have addr := act.widths.addresses _ le_rfl
  have add := AuxRate.offset addr (show 9 ≤ 3931 by decide)
  unfold RisePrice.addrBits at add
  unfold callWidth
  omega

/-- All three relevant entry PCs lie within this interval. -/
theorem code (act : RisePrice.Active (desc D H g a) D.d (entryWidth n L b) grow i hi xs u)
    {k : ℕ} (hk : k ≤ 3931) : (u.pc+k).size ≤ callWidth n L b :=
  (AuxRate.offset act.pc hk).trans (by unfold callWidth; omega)

#print axioms sourceWidth
#print axioms entryWidth
#print axioms callWidth
#print axioms sourceWidth_rate
#print axioms entryWidth_rate
#print axioms callWidth_rate
#print axioms source_le
#print axioms entry_le
#print axioms call_le
#print axioms W
#print axioms cacheFee
#print axioms W_rate
#print axioms cacheFee_rate
#print axioms seed_fits
#print axioms unsplit
#print axioms conditions
#print axioms active
#print axioms cursor
#print axioms code

end CVPRelease.PopArrays
