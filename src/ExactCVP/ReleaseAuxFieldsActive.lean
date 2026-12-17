import ExactCVP.ReleaseAuxFieldsInput

/-! # The live descriptor, unmodified records and the emitted forest arguments -/

namespace CVPRelease.AuxFields

open LinftySVP.Algorithm (Program State bits)
open RootReturn (Data)
open GramScale (columns rhs)
open ListSpine (variance desc Descent)
open RiseLoop (Request free base)
open SpineLaw (Table)
open AuxEntry (Job Valid)
open AuxSeal (child)
open CVP.Parameters (Cost HasRate)
open LinkRate (scale_rate const_rate mul_zero_rate)

variable {m n H g a L b i unit grow : ℕ} {D : Data m n} {P : Program} {s v u : State}
  {back : List (Spine.Frame n)} {hi : i+1 < (desc D H g a).frames.length} {xs : Table}

/-- This is the job at the call site of `AuxRequest.Budget`. The packed
columns, target, frame ordinal, cursor, and counted table are fixed by that site. -/
noncomputable abbrev popped (D : Data m n) (H g a i : ℕ)
    (hi : i+1 < (desc D H g a).frames.length) (xs : Table) (u : State) :=
  AuxRequest.job (desc D H g a) (columns D.A D.t) (rhs D.A D.t) i hi xs u

theorem active (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u)
    (limit : free u.mem ≤ (desc D H g a).firstFree + n*grow)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (pc : v.pc.size ≤ b) :
    RisePrice.Active (desc D H g a) D.d (sourceBits n L b) grow i hi xs u :=
  RisePrice.active (conditions h original hd hh pc) req limit

section Ports

variable {x : RiseLoop.Input m n} {d w : ℕ} {hj : i+1 < x.frames.length}

/-- The save and restore code uses exactly the nine protected magnitudes. -/
theorem saved_width (act : RisePrice.Active x d w grow i hj xs u) :
    RiseFrame.savedWidth u.mem ≤ w := by
  apply RiseFrame.savedWidth_le.mpr
  intro r hr
  have inside : r ∈ RisePrice.saved := by
    simp only [RisePrice.saved, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have fit := act.widths.kept r inside
  rw [RisePrice.signed_eq] at fit
  exact Nat.le_of_succ_le_succ fit

/-- This measures the records in the live memory, including the two
unreduced words at ordinal zero. It also bounds each individual address. -/
theorem record_widths (c : RisePrice.Conditions x v d w)
    (req : Request x P v unit i hj xs u) :
    ∀ r, r < x.frames.length → ∀ k, k < 6 →
      ScalarBounds.signedBits (u.mem (SpineRAM.top x.d r + k)) ≤ RisePrice.wordBits w ∧
      (SpineRAM.top x.d r + k).size ≤ w :=
  RisePrice.record_le c req.current.rows

theorem current_bits (act : RisePrice.Active x d w grow i hj xs u) (r : ℕ)
    (lo : 170 ≤ r) (hi : r ≤ 179) : bits (u.mem r) ≤ RisePrice.wordBits w := by
  have fit := act.widths.current r lo hi
  rw [RisePrice.signed_eq] at fit
  exact (Nat.le_succ _).trans fit

/-- The current pair is read at 171 and 172. The selection margin is
the parent's rescaled pair at 177 and 178, including for the first edge. -/
theorem published {j : Job m n} (act : RisePrice.Active x d w grow i hj xs u)
    (r : AuxEntry.Record j u.mem) :
    SpineRise.Fits (RisePrice.wordBits w) j.raw ∧
    SpineRise.Fits (RisePrice.wordBits w) j.margin := by
  rw [← r.pair, ← r.margin]
  exact ⟨⟨current_bits act 171 (by decide) (by decide),
          current_bits act 172 (by decide) (by decide)⟩,
         ⟨current_bits act 177 (by decide) (by decide),
          current_bits act 178 (by decide) (by decide)⟩⟩

/-- Bit allowance for every address up to the end of the suffix cache.
The size of the growth increment suffices even at an exponential cursor. -/
def movingBits (w G : ℕ) :=
  RisePrice.addrBits w G + LayerCache.maxIncrement w w + 6

theorem movingBits_rate {W G : Cost} (hw : HasRate W 0) (hg : HasRate G 0) :
    HasRate (fun n L => movingBits (W n L) (G n L)) 0 := by
  have first := scale_rate 3 (mul_zero_rate (hw.add (const_rate 1)) hw)
  have last := ((mul_zero_rate hw hw).add (scale_rate 3 hw)).add (const_rate 1)
  exact ((RisePrice.addrBits_rate hw hg).add (first.add last)).add (const_rate 6)

theorem after_cache (c : RisePrice.Conditions x v d w)
    (act : RisePrice.Active x d w grow i hj xs u) (growth : grow.size ≤ b) (k : ℕ) :
    (LayerCache.next (free u.mem + 9) m n k).size ≤ movingBits w b := by
  have inc : LayerCache.increment m n k ≤ LayerCache.maxIncrement w w := by
    refine (LayerCache.increment_le ..).trans ?_
    have := c.bounds.ambient
    have := c.bounds.rank
    unfold LayerCache.maxIncrement
    gcongr
  have small := (Setup.size_self _).trans inc
  have addr := act.widths.addresses _ le_rfl
  have extra := TrimRAM.size_sum (free u.mem) 9
  have lit : Nat.size 9 = 4 := by decide
  rw [LayerCache.affine]
  refine (TrimRAM.size_sum ..).trans ?_
  unfold movingBits RisePrice.addrBits at *
  omega

end Ports

/-- The very same emission is decoded both before the chart and after the
eight words of the selection problem have been allocated. -/
theorem emission {w : ℕ} (req : Request (desc D H g a) P v unit i hi xs u)
    (act : RisePrice.Active (desc D H g a) D.d w grow i hi xs u) (f : ℕ) :
    let j := popped D H g a i hi xs u
    SpineBudget.Emission n D.d j.parent j.cur
      (ForestArgs.emitArgs n j.cur.cols j.cur.result.index f) := by
  have e := act.args D.d D.a f
  rw [req.parent.args] at e
  exact e

/-- Widths of the actual cache-leaf projection and its unscaled rational
variance. Only the column index is cast. The target is the projected point
of the original input and is never chosen separately. -/
theorem projection (h : Descent D H g a P s v)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    (hi : i+1 < (desc D H g a).frames.length) (xs : Table) (u : State) :
    let j := popped D H g a i hi xs u
    LevelBits.inputWidth j.basis j.point ≤ InputBounds.W L ∧
    ScalarBounds.ratBits j.cur.variance ≤ InputBounds.W L := by
  intro j
  have member : j.cur ∈ (desc D H g a).frames.reverse.reverse := by
    rw [List.reverse_reverse]
    exact List.getElem_mem hi
  have f := (transport h original).fields j.cur member
  exact ⟨LevelBits.inputWidth_le_iff.mpr
    ⟨fun r k => f.matrix r (Fin.cast j.rank_eq.symm k), f.target⟩,
    CenterBits.fits_iff.mp (frame_bounds D H g a original hi).variance⟩

/-- Reindexing to the search cut preserves the counted list, including a
nonempty list with stride zero. -/
theorem child_count {j : Job m n} (ok : Valid j) :
    (child ok).length = j.rows.length := by
  rw [AuxSeal.child_eq, SpineLaw.reindex, List.length_map]

theorem live_count (h : Descent D H g a P s v)
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem) :
    let ok := (AuxRequest.facts h.original req high).1
    (child ok).length = xs.length ∧ (u.mem 168).toNat = (child ok).length := by
  intro ok
  have eq : (child ok).length = xs.length :=
    (child_count ok).trans ((popped D H g a i hi xs u).rows_length.trans (List.length_map _))
  exact ⟨eq, by rw [req.bank.table.count, Int.toNat_natCast, eq]⟩

#print axioms active
#print axioms saved_width
#print axioms record_widths
#print axioms published
#print axioms movingBits
#print axioms movingBits_rate
#print axioms after_cache
#print axioms emission
#print axioms projection
#print axioms child_count
#print axioms live_count

end CVPRelease.AuxFields
