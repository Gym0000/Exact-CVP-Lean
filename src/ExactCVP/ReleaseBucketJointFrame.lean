import ExactCVP.ReleaseBucketJointWorker

/-! # Caller protection and recoverable output -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


variable {u n a b p Q : ℕ} {xs : List (Coeff n)} {φ : Sample xs.length n}
  {m z : Memory} {s v t : State}

theorem order (u n p : ℕ) :
    p ≤ xp u n p ∧ xp u n p ≤ l u n p ∧ l u n p < out u n p := by
  unfold out j h r l xp ep
  have := Nat.zero_le ((2:ℕ)^k u)
  omega

theorem tail_cases (hit : a ∈ tailWrites p Q xs φ) :
    (20 ≤ a ∧ a < 46) ∨ a = 256 ∨ (214 ≤ a ∧ a < 216) ∨
    (220 ≤ a ∧ a < 222) ∨ (xp xs.length n p ≤ a ∧ a < out xs.length n p - 1) ∨
    (out xs.length n p ≤ a ∧ a < frontier xs.length n p (emitted Q φ xs)) := by
  rw [tailWrites, Finset.mem_union, ParityRows.mem_writes, Narrow.mem_writes,
    FlexBucket.emitted_eq] at hit
  change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨
    (l xs.length n p ≤ a ∧ a < out xs.length n p - 1) ∨
    (out xs.length n p ≤ a ∧ a < frontier xs.length n p (emitted Q φ xs)) at hit
  obtain ⟨_,_,ord⟩ := order xs.length n p
  unfold l at hit ord
  omega

/-- A write is confined to the actual scratch registers, headers, control
cell and two intervals on either side of the untouched sentinel. -/
theorem write_cases (hit : a ∈ writes p Q xs φ) :
    (20 ≤ a ∧ a < 46) ∨ (200 ≤ a ∧ a < 216) ∨ (220 ≤ a ∧ a < 222) ∨ a = 256 ∨
    (p ≤ a ∧ a < out xs.length n p - 1) ∨
    (out xs.length n p ≤ a ∧ a < frontier xs.length n p (emitted Q φ xs)) := by
  obtain ⟨_,_,_⟩ := order xs.length n p
  rcases Finset.mem_union.mp hit with draw | rest
  · have := BucketDraw.write_cases draw
    omega
  · have := tail_cases rest
    omega

/-- This frame holds even in mid-call. It includes all five input words. -/
structure Frame (b p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n)
    (m z : Memory) : Prop where
  outside : SameOutside (writes p Q xs φ) m z
  saved : ∀ a, 46 ≤ a → a < 200 → z a = m a
  inputs : BucketDraw.Entry z xs.length n Q b p
  rows : Edge.TableAt z b xs.get
  high : ∀ a, 256 < a →
    (a < p ∨ a = out xs.length n p - 1 ∨ frontier xs.length n p (emitted Q φ xs) ≤ a) →
      z a = m a

theorem frame (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (entry : BucketDraw.Entry m xs.length n Q b p) (rows : Edge.TableAt m b xs.get)
    (fr : SameOutside (writes p Q xs φ) m z) : Frame b p Q xs φ m z := by
  have clean (a : ℕ) (ha : 46 ≤ a) (hb : a < 200) : a ∉ writes p Q xs φ := by
    intro hit
    have := write_cases hit
    obtain ⟨_,_,_⟩ := order xs.length n p
    omega
  have prior (a : ℕ) (high : 256 < a)
      (free : a < p ∨ a = out xs.length n p - 1 ∨ frontier xs.length n p (emitted Q φ xs) ≤ a) :
      z a = m a := by
    apply fr
    intro hit
    have := write_cases hit
    obtain ⟨_,_,_⟩ := order xs.length n p
    unfold frontier at *
    omega
  refine ⟨fr, fun a ha hb => fr a (clean a ha hb),
    entry.frame fr (fun i hi hj => clean i (by omega) (by omega)), ?_, prior⟩
  intro i j
  have := Edge.flat_bound i j
  exact (prior _ (by omega) (.inl (by omega))).trans (rows i j)

theorem keep_tape (hp : 258 ≤ p) (tape : TapeRAM.Resident m p (BucketDraw.encode φ))
    (fr : SameOutside (tailWrites p Q xs φ) m z) :
    TapeRAM.Resident z p (BucketDraw.encode φ) := by
  intro i
  refine (fr _ ?_).trans (tape i)
  intro hit
  have := tail_cases hit
  obtain ⟨_,_,_⟩ := order xs.length n p
  rw [BucketDraw.xp_eq] at *
  omega

/-- The state alone supplies both the payload start and the exclusive
end. A rejected count is never used as a read length. -/
def pointer (m : Memory) := (m 213).toNat
def extent (m : Memory) := if m 215 = 1 then (m 214).toNat else 0
def next (m : Memory) := pointer m + 2 * extent m

/-- Read all fields jointly. The list consists of original zero-based
positions, even when two occurrences have identical signed rows. -/
structure View (u n : ℕ) where
  draw : Sample u n
  words : Bool × ℕ × List (ℕ × ℕ)
  overflow : Bool
  start : ℕ
  stop : ℕ

def observe (u n : ℕ) (t : State) : View u n :=
  ⟨BucketDraw.readDesc u n t, R.Check.readWords t.mem, overflow t.mem,
    pointer t.mem, next t.mem⟩

def reference (p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n) : View xs.length n :=
  let K := (TileRows.hashPairs φ xs).length
  ⟨φ, (decide (K ≤ Q), K, (selected Q φ xs).map R.Check.positions),
    decide (Q < K), out xs.length n p, frontier xs.length n p (emitted Q φ xs)⟩

namespace Output
variable (d : Output p Q xs φ z)
include d

theorem base : pointer z = out xs.length n p := by
  rw [pointer, d.result.answer.1, Int.toNat_natCast]
  rfl

theorem size : extent z = emitted Q φ xs := by
  rw [extent, d.result.flag, d.result.count, Int.toNat_natCast, emitted]
  split <;> simp

theorem stop : next z = frontier xs.length n p (emitted Q φ xs) := by
  rw [next, d.base, d.size]
  rfl

theorem ids : LabelMaterial.IdsAt z (pointer z) (pairedIDs Q φ xs) := by
  rw [d.base]
  exact d.result.ids

theorem read_ids : R.Check.readPairs z (pointer z) (extent z) =
    (selected Q φ xs).map R.Check.positions := by
  rw [d.base, d.size]
  exact d.result.raw_ids

theorem next_bound (pos : 0 < xs.length) :
    next z ≤ p + len xs.length n + xs.length*n + 8*xs.length + 1 + 2*Q := by
  rw [d.stop]
  exact frontier_bound pos ((emitted_bound φ).trans (min_le_right ..))

end Output

theorem readback (d : Output p Q xs φ t.mem)
    (tape : TapeRAM.Resident t.mem p (BucketDraw.encode φ)) :
    BucketDraw.readDesc xs.length n t = φ ∧ observe xs.length n t = reference p Q xs φ := by
  have via : BucketDraw.readDesc xs.length n t = φ :=
    (BucketDraw.readDesc_eq (Q := Q) (p := p) d.loaded.1).trans
      ((BucketDraw.read_eq tape).trans (BucketDraw.decode_encode φ))
  refine ⟨via, ?_⟩
  rw [observe, via, d.result.words, d.result.exceeded, d.base, d.stop]
  rfl

#print axioms frame
#print axioms keep_tape
#print axioms Output.ids
#print axioms readback

end CVPRelease.BucketJoint
