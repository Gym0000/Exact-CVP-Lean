import ExactCVP.ReleaseGroupOrderSpec

/-!
# Workspace and resident sorted data

The two final sweeps use registers 208 for the temporary end table and
204 for the interleaved output. A sweep can have a write range of any
length, independent of its iteration count. Its exit restores the exact
position and control registers of the Slots interface.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

/-- All ranges may be permuted. No assumption concerns their old contents. -/
structure Layout (w : Window) (src dst tab stop out u b : ℕ) : Prop where
  base : StableLast.Layout w src dst tab u b
  scratch : Area w stop u
  dest : Area w out (2*u)
  keyStop : apart src u stop u
  idStop : apart dst u stop u
  tabStop : apart tab u stop u
  keyOut : apart src u out (2*u)
  idOut : apart dst u out (2*u)
  tabOut : apart tab u out (2*u)
  stopOut : apart stop u out (2*u)

theorem Layout.adjacent (high : 256 < src) (fit : src+6*u ≤ w.hi)
    (width : StableLast.wordBits u b ≤ (w.env 0).width) :
    Layout w src (src+u) (src+2*u) (src+3*u) (src+4*u) u b :=
  ⟨StableLast.Layout.adjacent high (by omega) width,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl (by omega), Or.inl (by omega),
    Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩

theorem Layout.space (lay : Layout w src dst tab stop out u b) : Slots.Space w src dst tab u :=
  ⟨lay.base.buffers.dest.high, lay.base.buffers.dest.bound, lay.base.destSep, lay.base.buffers.sep⟩

/-- The scan parameters, stable permutation and dictionary. No traversal
register is part of this invariant. -/
structure Resident (src dst tab stop out b : ℕ) (f : Fin u → ℕ) (m : Memory) : Prop where
  sorted : Radix.SortedIDs src dst b f (List.finRange u) m
  table : m 207 = (tab : ℤ)
  stored : KeysAt m tab (home f)
  scratch : m 208 = (stop : ℤ)
  dest : m 204 = (out : ℤ)

theorem resident_of_slots (slots : Slots.SortedSlots src dst tab b f (List.finRange u) m)
    (scratch : m 208 = (stop : ℤ)) (dest : m 204 = (out : ℤ)) :
    Resident src dst tab stop out b f m :=
  ⟨slots.sorted, slots.result.saved.table, slots.stored, scratch, dest⟩

theorem Resident.ordered (h : Resident src dst tab stop out b f m) :
    Slots.Ordered f (Radix.passes f (List.finRange u) b) :=
  ⟨h.sorted.perm,h.sorted.ordered⟩

theorem Resident.slots (h : Resident src dst tab stop out b f m)
    (pos : Groups.Position u 0 m) (ctrl : m ctl = 1) :
    Slots.SortedSlots src dst tab b f (List.finRange u) m := by
  have a := h.sorted.saved.args
  exact ⟨List.Perm.refl _,h.sorted,
    ⟨a.source,a.dest,a.rows,h.table,h.sorted.saved.keys,h.sorted.output⟩,pos,ctrl,h.ordered,h.stored⟩

theorem Resident.last (h : Resident src dst tab stop out b f m) (i : Fin u) :
    m (dst+finalOffset f i) = ((representative f i).val : ℤ) := by
  have stable : ((Radix.passes f (List.finRange u) b).drop (home f i)).take
      (Slots.multiplicity f (f i)) = Pilot.B.ids f (f i) :=
    (h.ordered.slice (f i)).trans (h.sorted.stable (f i))
  have lt := (offset_lt f i).trans_eq h.ordered.length.symm
  rw [Radix.ids_iff.mpr h.sorted.output _ lt, representative_eq]
  congr 2
  have j := last_index f i
  rw [← stable] at j
  have hit := List.getElem_of_eq stable j
  rw [List.getElem_take,List.getElem_drop] at hit
  exact hit

variable {p cap : ℕ}

theorem other_range {q j : ℕ} (high : 256 < q) (sep : apart q u p cap)
    (fr : SameOutside (Distinct.scanWrites p cap) m v) (hj : j < u) :
    v (q+j) = m (q+j) := by
  unfold apart at sep
  exact fr _ (by rw [Distinct.mem_scanWrites]; omega)

theorem Resident.frame (h : Resident src dst tab stop out b f m)
    (lay : Layout w src dst tab stop out u b) (high : 256 < p)
    (ks : apart src u p cap) (ds : apart dst u p cap) (ts : apart tab u p cap)
    (fr : SameOutside (Distinct.scanWrites p cap) m v) :
    Resident src dst tab stop out b f v := by
  have reg := fun j (lo : 200 ≤ j) (hi : j < 256) => StableLast.scan_reg high fr lo hi
  have a := h.sorted.saved.args
  have data : Radix.Input v src dst (2^b) f :=
    ⟨⟨(reg _ (by decide) (by decide)).trans a.source, (reg _ (by decide) (by decide)).trans a.dest,
      (reg _ (by decide) (by decide)).trans a.rows, (reg _ (by decide) (by decide)).trans a.place⟩,
      fun i => (other_range lay.base.table.high ks fr i.isLt).trans (h.sorted.saved.keys i)⟩
  have ids := Radix.ids_iff.mpr h.sorted.output
  refine ⟨⟨data, (reg _ (by decide) (by decide)).trans h.sorted.done, Radix.ids_iff.mp ?_,
    h.sorted.perm, h.sorted.ordered, h.sorted.stable⟩, (reg _ (by decide) (by decide)).trans h.table,
    fun i => (other_range lay.space.high ts fr i.isLt).trans (h.stored i),
    (reg _ (by decide) (by decide)).trans h.scratch, (reg _ (by decide) (by decide)).trans h.dest⟩
  intro j hj
  exact (other_range lay.base.buffers.work.high ds fr (hj.trans_eq h.ordered.length)).trans (ids j hj)

/-- A charged forward sweep with independent write capacity and with
the final machine registers exposed. -/
theorem sweep_run {body : Text} {t : ℕ} (I : ℕ → Memory → Prop)
    (room : 256 < w.hi) (hu : u ≤ w.hi) (hd : 256 < p) (rows : m 202 = (u : ℤ))
    (init : I 0 m)
    (stable : ∀ k {s v}, SameOutside Radix.motion s v → I k s → I k v)
    (step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w body s t (Radix.inner p cap) (I (k+1))) :
    Runs w (Radix.sweep body) m (3 + (u*((t+2)+3)+3)) (Distinct.scanWrites p cap)
      (fun v => I u v ∧ Groups.Position u 0 v ∧ v ctl = 1) := by
  let J (j : ℕ) (s : Memory) := j ≤ u ∧ I (u-j) s ∧ Groups.Position (u-j) j s
  have first : Runs w (block Radix.start) m 3 (Distinct.scanWrites p cap) (J u) :=
    (Radix.start_run room hu rows).mono Finset.subset_union_left le_rfl (by
      rintro v fr ⟨idx,rem,one⟩
      unfold J
      rw [Nat.sub_self]
      exact ⟨le_rfl,stable 0 fr init,by simpa using idx,rem,one⟩)
  apply first.seq_same
  intro s _ hs
  have ctrl : ctl ∈ Radix.motion := by simp [Radix.motion]
  have keep (j : ℕ) (a : Memory) (h : J j a) : J j (a.update ctl 1) := by
    obtain ⟨le,inv,idx,rem,one⟩ := h
    refine ⟨le,stable _ ((SameOutside.refl Radix.motion a).update ctrl 1) inv, ?_, ?_, ?_⟩ <;>
      simp [Finsupp.update_apply, show ctl = 256 from rfl, idx, rem, one]
  apply Runs.whilePos (r := r[21]) (I := J) room (Finset.mem_union_left _ ctrl) hs
  · rintro j a ⟨le,_,pos⟩
    change (0 < a 21 ↔ j ≠ 0) ∧ bits (a 21) ≤ _
    rw [pos.rem]
    exact ⟨by omega, address_word (le.trans hu)⟩
  · rintro j a ⟨le,inv,idx,rem,one⟩
    have hk : u-(j+1) < u := by omega
    have succ : u-(j+1)+1 = u-j := by omega
    have result := step _ hk a idx one inv
    rw [succ] at result
    refine (result.mono (F := Distinct.scanWrites p cap) (next := fun y =>
      I (u-j) y ∧ Groups.Position (u-(j+1)) (j+1) y)
      Finset.subset_union_right le_rfl ?_).seq_same ?_
    · intro y fr iy
      exact ⟨iy, (fr _ (Radix.inner_avoids hd (by decide))).trans idx,
        (fr _ (Radix.inner_avoids hd (by decide))).trans rem,
        (fr _ (Radix.inner_avoids hd (by decide))).trans one⟩
    · rintro y _ ⟨iy,ix,left,unit⟩
      refine (Radix.next_run room (hk.trans_le hu) (show j < w.hi by omega) ix left unit).mono
        Finset.subset_union_left le_rfl ?_
      rintro a' fr ⟨next,remaining,unit'⟩
      exact keep _ _ ⟨by omega,stable _ fr iy,succ ▸ next,remaining,unit'⟩
  · intro a h
    have final := keep _ _ h
    unfold J at final
    rw [Nat.sub_zero] at final
    exact ⟨final.2.1,final.2.2,by simp⟩

#print axioms sweep_run

end CVPRelease.GroupOrder
