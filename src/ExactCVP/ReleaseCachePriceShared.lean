import ExactCVP.ReleaseCachePriceTrial

/-! # One descent for both targets, with the actual raw selector pair -/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (Memory State Program bits run)
open LinftySVP.Algorithm.Structured (At)
open CVP.Parameters (Schedule HasRate Cost)
open Spec (Basis Coeff cvpBits)
open GramCore (Data Column)
open GramRebase (cache scale)
open WarmClear (readX readV scaleAt gramBase)
open ActualTags (queries)
open HotSetup (finish)
open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open PickScan (Fraction)
open SpineBudget (basis)
open Greedy (Tapes)
open GridSwitch (listAt)
open GridSolve (decode)

variable {m n b a g F k L : ℕ} {A B : Basis m n} {t : Fin m → ℚ}
    {X : Data m n} {y : Column m} {D : ℤ} {p : Fraction} {q : ℚ}
    {P : Program} {s z : State} {C : LevelReuse.Cache n}

/-- One polynomial for the next site after either allocation. -/
def nextSize (b : ℕ) := fields b + cursorBits b

theorem nextSize_poly : Poly nextSize 2 := fields_poly.add cursorBits_poly

theorem le_nextSize (b : ℕ) : b ≤ nextSize b := (le_fields b).trans (Nat.le_add_right ..)

/-- Numerical version of the layer handoff. It applies even when k lies
outside the range of valid machine offsets. -/
theorem after_layer (h : Sizes b X y D) (front : F.size ≤ b) (raw : Raw b p)
    (A : Basis m n) (q : ℚ) (k : ℕ) :
    Prices (nextSize b) (LayerCache.next F m n k) (LayerCache.cacheBase F m n k)
      (LayerCache.columns X y k) (LayerCache.rhs X y k) (scale X y D k)
      (Projector.image A k) p q := by
  have top := (layer_bits h.rows h.rank front k).trans (Nat.le_add_left (cursorBits b) (fields b))
  have base := Nat.size_le_size (LayerCache.order F m n k).2.2.2.2.le
  exact prices ((h.project k).mono (Nat.le_add_right ..)) top (base.trans top)
    (raw.mono (le_nextSize b)) _ _

theorem SpineRun.next (h : SpineRun b a F L A q C p P s z) :
    F ≤ (z.mem 217).toNat ∧ (z.mem 217).toNat.size ≤ nextSize b := by
  have width := h.bitsOut
  rw [h.cursor,Setup.bits_nat] at width
  rw [h.cursor,Int.toNat_natCast]
  exact ⟨Nat.le_add_right ..,width.trans (Nat.le_add_left ..)⟩

/-- Both ends of every reverse record are valid layer offsets. Even the
very first cut may be zero. Neither offsets nor ranks need to be supplied
by a successful filter or forest. -/
theorem SpineRun.frames (h : SpineRun b a F L A q C p P s z)
    (d : Instance b X y D A t) :
    ∀ f ∈ SpineRAM.readBackwards n z.mem,
      f.start ≤ n ∧ f.finish ≤ n ∧ f.remaining ≤ f.cols ∧
      ∀ k ∈ [f.start, f.finish],
        Instance (fields b) (LayerCache.columns X y k) (LayerCache.rhs X y k)
          (scale X y D k) (Projector.image A k) (projectOff A k t) := by
  intro f hf
  have tr := (h.shared t (SpineLaw.confidence n)).trace
  have lo := (tr.context f (List.mem_reverse.mpr hf)).bounded
  have hi := f.finish_le lo
  refine ⟨lo,hi,by rw [f.remaining_eq]; exact Nat.sub_le ..,fun k hk => d.suffix ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  omega

variable {c : Schedule} {h j i : ℕ} {x : Tapes n} {us : List (Coeff n)}
    {w : TapeRAM.Tape n} {entry : State}

/-- A single placed invocation using the left cache. The host supplies
the six ports and preserves the live high data while setting them. No
assumption is made on the scratch or on the future record bank. The same
record list has the correct shared law and payment for both targets.
Both original packed instances and caches remain callable afterwards. -/
theorem Trial.descent (o : Trial c h j F B t x us w s z)
    (hi : i < (listAt (basis B x) (CVP.Parameters.hot c n)).length)
    (keep : FlagBank.Before (finish F m n) z.mem entry.mem)
    (rank : entry.mem 205 = (n : ℤ)) (loc : entry.mem 210 = ((z.mem 233).toNat : ℤ))
    (off : entry.mem 211 = 0)
    (raw : rawAt entry.mem 212 = rawAt z.mem ((z.mem 119).toNat + 2*i))
    (ptr : entry.mem 217 = (finish F m n : ℤ))
    (live : entry.halted = false) (site : At P entry.pc (SpineRAM.program entry.pc))
    (host : P.length.size ≤ h) :
    let A := basis B x
    let b := gateSize c h n (cvpBits B t).length
    let g := (listAt A (CVP.Parameters.hot c n))[i]
    let p := rawAt z.mem ((z.mem 119).toNat + 2*i)
    let l := (z.mem 219).toNat
    let r := (z.mem 232).toNat
    let left := (z.mem 233).toNat
    let right := (z.mem 234).toNat
    let next := fun (v : State) (j a : ℕ) (y : Fin m → ℚ) =>
      Resident (nextSize b) (v.mem 217).toNat (gramBase j m n) a (readX z.mem j m n)
        (readV z.mem j m n) (z.mem (scaleAt j m n)) A y v.mem
    ∃ v, SpineRun b left (finish F m n) P.length A (decode g)
        (cache (z.mem (scaleAt l m n)) (readX z.mem l m n) (readV z.mem l m n)) p P entry v ∧
      SpineRAM.readInput v.mem (finish F m n) = GridFilter.fraction g ∧
      (∀ y : Fin m → ℚ, ∀ u, SpineBudget.Payment A y (decode g) (CVP.Parameters.hot c n) u
        (SpineRAM.readBackwards n v.mem)) ∧
      next v l left (queries A t w).1 ∧ next v r right (queries A t w).2 ∧
      (∀ y : Fin m → ℚ, ∀ R, SpineLaw.Agreement A y (decode g) R (SpineRAM.readBackwards n v.mem)) ∧
      Edge.TableAt v.mem (CanonRows.nextFree j m n) us.get := by
  intro A b g p l r left right next
  obtain ⟨eq,seed,mem,_⟩ := o.hot_prices hi
  have ll := o.shifted.left.resident
  have rr := o.shifted.right.resident
  have hb : h ≤ b := (hotSize_le ..).2.2
  have safe := ll.room
  have low := ll.high
  obtain ⟨v,path⟩ := ll.descent seed (s := entry)
    (fun _ lo hi => keep _ (low.trans lo) (hi.trans_le safe))
    rank loc off raw ptr live site (host.trans hb)
  have before := keep.seq path.old le_rfl
  have step := path.next
  have rows := o.returned.rows
  exact ⟨v,path,path.first.trans eq,fun y u => path.payment (List.mem_filter.mp mem).2 y u,
    ll.keep before step.1 step.2 (le_nextSize b),rr.keep before step.1 step.2 (le_nextSize b),
    path.shared,FlagBank.table rows.data rows.high rows.room before⟩

#print axioms nextSize_poly
#print axioms after_layer
#print axioms SpineRun.frames
#print axioms Trial.descent

end CVPRelease.CachePrice
