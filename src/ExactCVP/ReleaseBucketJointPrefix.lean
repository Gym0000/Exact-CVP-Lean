import ExactCVP.ReleaseBucketJointLaw

/-! # Write prefixes up to the actual exit on each draw -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open BucketDraw (ticks)

variable {n b p Q i : ℕ} {xs : List (Coeff n)} {φ : Sample xs.length n}
    {P : Program} {s v t : State}

/-- Straight through the key production loop the instruction count is
common to every branch. This is an ordinary library prefix for the whole
323-instruction text, under arbitrary placement. -/
theorem prefixIn {m : Memory} (h : Input b p Q xs m) :
    PrefixIn code m
      (ticks xs.length n + ParityRows.clientTicks xs.length n (k xs.length))
      (BucketDraw.writes xs.length n p ∪
        ParityRows.clientWrites (xp xs.length n p) (l xs.length n p)
          (r xs.length n p) xs.length n) := by
  rintro P s rfl live place
  obtain ⟨start,_,_,d⟩ := path h live place
  apply B.drawWritePrefix_map d.first.law
    (writePrefix_mono d.first.writes Finset.subset_union_left)
  intro a
  have ready := handoff h.lo h.sep h.rows (d.draw a)
  let H := max (r xs.length n p + xs.length) (2^k xs.length)
  obtain ⟨_,ex,_⟩ := ParityRows.client_exact (W := ParityRows.window H xs.length n
    (ParityRows.magnitudeWidth xs.get)) ready h.lo h.sep le_rfl le_rfl (le_max_left ..)
    (le_max_right ..) (ParityRows.fits xs.get) (ParityRows.window_wide ..)
  refine writePrefix_mono (ex.writes P (start a) rfl (d.draw a).live ?_)
    Finset.subset_union_right
  rw [(d.draw a).pc]
  change At P s.pc (fragment ctl (.seq (lowered BucketDraw.code)
    (.seq (lowered ParityRows.parityText)
      (.seq (lowered B.hashCode) (lowered ParityRows.afterHash)))) s.pc) at place
  rw [show ParityRows.clientText = .seq ParityRows.parityText B.hashCode from rfl]
  change At P _ (fragment ctl (.seq (lowered ParityRows.parityText) (lowered B.hashCode)) _)
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  have tail := place.second
  rw [LinftySVP.Algorithm.Structured.fragment_seq,
    LinftySVP.Algorithm.Structured.fragment_seq, ← List.append_assoc] at tail
  exact tail.left

/-- At later times a caller may already be executing on a shorter branch.
Use the actual random boundary when specifying a prefix on a longer one. -/
def During (P : Program) (s v : State) (d i : ℕ) (y : State) : Prop :=
  (i < d ∧ y ∈ (run P i s).support) ∨ (d ≤ i ∧ y ∈ (run P (i-d) v).support)

variable {start finish : Sample xs.length n → State} {duration : Sample xs.length n → ℕ}

namespace Path
variable (d : Path P s b p Q xs start finish duration)
include d

theorem prefix_frame (a : Sample xs.length n) (hi : i ≤ total duration a)
    (hy : During P s (start a) (ticks xs.length n) i t) :
    t.halted = false ∧ Frame b p Q xs a s.mem t.mem ∧
      t.time ≤ s.time + charge p Q P.length xs (emitted Q a xs) ∧
      TapeRAM.baseline t ≤ TapeRAM.baseline s + 2*charge p Q P.length xs (emitted Q a xs) := by
  have finishTime := (d.paid a).time
  have aux : t.halted = false ∧ SameOutside (writes p Q xs a) s.mem t.mem ∧
      t ∈ (run P i s).support ∧ t.time ≤ s.time + charge p Q P.length xs (emitted Q a xs) := by
    rcases hy with ⟨early,hx⟩ | ⟨late,hx⟩
    · obtain ⟨ok,fr,time,_⟩ := d.first.prefix_safe early.le hx
      have bound := (Nat.le_add_right (ticks xs.length n) (duration a)).trans (d.paid a).bound
      exact ⟨ok, fr.mono Finset.subset_union_left, hx,
        time.trans (Nat.add_le_add_left (charge_le bound) _)⟩
    · let j := i-ticks xs.length n
      have ret := (d.tail a).ret
      have hj : j ≤ duration a := by unfold j; unfold total at hi; omega
      have mem : t ∈ (run P i s).support := by
        rw [← Nat.add_sub_of_le late, LinftySVP.Algorithm.run_add]
        exact (PMF.mem_support_bind_iff ..).mpr
          ⟨_,d.first.physical (Truncate.mem_uniform a),hx⟩
      obtain ⟨u,hu⟩ := (run P (duration a - j) t).support_nonempty
      have eq : u = finish a := by
        have hit : u ∈ (run P (duration a) (start a)).support := by
          rw [← Nat.add_sub_of_le hj, LinftySVP.Algorithm.run_add]
          exact (PMF.mem_support_bind_iff ..).mpr ⟨t,hx,hu⟩
        rw [ret.result] at hit
        exact (PMF.mem_support_pure_iff ..).mp hit
      subst u
      refine ⟨?_,(d.draw a).frame.union_trans (ret.frame _ hj _ hx),mem,
        (FasterSVP.RAM.run_mono _ _ _ _ hu).1.trans finishTime⟩
      by_contra bad
      rw [LinftySVP.Algorithm.run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad)] at hu
      exact bad (((PMF.mem_support_pure_iff ..).mp hu) ▸ ret.live)
  obtain ⟨ok,fr,mem,time⟩ := aux
  have := TapeRAM.run_growth mem
  exact ⟨ok,frame d.input.lo d.input.sep d.input.entry d.input.rows fr,time,by omega⟩

/-- Full prefix at the instruction level, using the branch duration.
The body of the caller is outside both write judgements. -/
theorem writes_on (a : Sample xs.length n) (hi : i < total duration a)
    (hy : During P s (start a) (ticks xs.length n) i t) (ok : t.halted = false)
    (cell : ℕ) (hit : BucketDraw.WritesCell P t cell) :
    cell ∈ writes p Q xs a := by
  obtain ⟨op,fetch,wr⟩ := hit
  by_cases early : i < ticks xs.length n
  · have hx : t ∈ (run P i s).support := by
      rcases hy with h|h
      · exact h.2
      · omega
    exact Finset.mem_union_left _ (d.first.writes i early t hx ok op fetch cell wr)
  · have hx : t ∈ (run P (i - ticks xs.length n) (start a)).support := by
      rcases hy with h|h
      · omega
      · exact h.2
    unfold total at hi
    exact Finset.mem_union_right _ ((d.tail a).ret.writes _ (by omega) t hx ok op fetch cell wr)

end Path

#print axioms prefixIn
#print axioms Path.prefix_frame
#print axioms Path.writes_on

end CVPRelease.BucketJoint
