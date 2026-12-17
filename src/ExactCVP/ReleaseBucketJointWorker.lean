import ExactCVP.ReleaseBucketJointGate

/-! # The full worker with a reduced write set -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


namespace Narrow

open Pilot.R
open FlexBucket (Batch)

variable {u n k : ℕ} (I : Batch u n k) {m z : Memory}

/-- Specialize the two-sort composition of FlexBucket to the new frame. -/
theorem desc_keep_sort {p : ℕ} (hp : 257 < p) (hd : I.Desc m)
    (fr : SameOutside (byKeyWrites u (2^k) p) m z) : I.Desc z := by
  apply I.desc_frame hd
  intro a ha hb
  exact fr a (by simp only [byKeyWrites, Finset.mem_union, mem_scratch, mem_rg]; omega)

/-- The first sort preserves the right-hand keys. The second preserves
the full first table, including every in-bucket source position. -/
theorem bothSort_run (good : Good u k) (hp : 258 ≤ I.p) (input : I.Keyed m) :
    Runs I.win R.Input.bothSort m ((3+41*(u+1))+(3+41*(u+1))) (writes I) I.Sorted := by
  obtain ⟨de,left,right⟩ := input
  have pow0 : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  obtain ⟨_,ru,_,rC,_,_,_,_,a,_,c,_,_⟩ := id de
  have low := I.low_l hp
  have high := I.low_h hp
  have endh : I.h + 2^k + 2^k + u = I.j := rfl
  have hl : I.l+u = I.r := rfl
  have hr : I.r+u = I.h := rfl
  have top := I.mid_le good
  have first := byKey_run (w := I.win) (s := ⟨209, by decide⟩) (d := ⟨211, by decide⟩)
    good I.f_lt (.inl rfl) (.inl rfl) ru rC a c left low (by omega) (by omega)
  have both := first.seq (t₂ := byKey ⟨210, by decide⟩ ⟨212, by decide⟩)
    (F := byKeyWrites u (2^k) I.j) (j := 3+41*(u+1)) (next := I.Sorted) (by
      intro s fs out
      have de' := desc_keep_sort I high de fs
      have right' : B.KeysAt s I.r I.g := by
        intro i
        exact (fs _ (by simp only [byKeyWrites, Finset.mem_union, mem_rg, mem_scratch]; omega)).trans (right i)
      obtain ⟨_,ru',_,rC',_,_,_,_,_,b',_,d',_⟩ := id de'
      have second := byKey_run (w := I.win) (s := ⟨210, by decide⟩) (d := ⟨212, by decide⟩)
        good I.g_lt (.inr rfl) (.inr rfl) ru' rC' b' d' right' (by omega) (by omega) top
      apply second.result
      intro z fz res
      refine ⟨desc_keep_sort I (p := I.j) (by omega) de' fz, sortedKeep out ?_, res⟩
      intro i hi hit
      exact fz i (by simp only [byKeyWrites, Finset.mem_union, mem_scratch, mem_rg]; omega))
  apply both.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  rw [mem_writes, Batch.out]
  simp only [byKeyWrites, Finset.mem_union, mem_rg, mem_scratch] at hi
  omega


theorem resident (good : Good u k) (hp : 258 ≤ I.p)
    (hash : Runs I.win B.hashCode m (B.HashRAM.hashTicks u n k)
      (ParityRows.hashWrites I.l I.r u) I.Keyed) :
    Runs I.win R.workText m (R.coreSteps u n k I.emitted) (writes I) (Answer I) := by
  have sub : ParityRows.hashWrites I.l I.r u ⊆ writes I := by
    intro a ha
    rw [ParityRows.mem_hashWrites] at ha
    rw [mem_writes]
    have := I.out_eq
    have : I.r = I.l+u := rfl
    have := good.buckets
    omega
  unfold workText coreSteps
  apply (hash.mono sub (B.HashRAM.hashTicks_bound ..) (fun _ _ h => h)).seq_same
  intro y _ keys
  apply (bothSort_run I good hp keys).seq_same
  exact fun _ _ => gate I good hp

end Narrow

variable {b p Q n : ℕ} {xs : List (Coeff n)} {φ : Sample xs.length n} {m y z : Memory}

abbrev win (p Q : ℕ) (xs : List (Coeff n)) :=
  window xs.length n p Q (ParityRows.magnitudeWidth xs.get)

def tailWrites (p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n) :=
  ParityRows.writes (xp xs.length n p) xs.length n ∪ Narrow.writes (request p Q φ xs)

def writes (p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n) :=
  BucketDraw.writes xs.length n p ∪ tailWrites p Q xs φ

/-- All the resident fields needed after the work call. -/
structure Output (p Q : ℕ) (xs : List (Coeff n)) (φ : Sample xs.length n)
    (z : Memory) : Prop where
  result : FlexBucket.Result p Q φ xs z
  loaded : (request p Q φ xs).Loaded z
  parity : Edge.TableAt z (xp xs.length n p) (fun i a => xs.get i a % 2 + 1)
  cursor : (TileRows.hashPairs φ xs).length ≤ Q →
    z 20 = (frontier xs.length n p (emitted Q φ xs) : ℤ)

/-- Use the pilot hash certificate at the matrix-first descriptor, then
the two small-frame sorts, the gate, and exactly the indicated emission. -/
theorem worker (pos : 0 < xs.length) (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (a : Prepared b p Q xs φ m y) :
    Runs (win p Q xs) R.workText y
      (R.coreSteps xs.length n (k xs.length) (emitted Q φ xs))
      (Narrow.writes (request p Q φ xs)) (Output p Q xs φ) := by
  let I := request p Q φ xs
  have hp : 258 ≤ p := by omega
  have good : R.Good xs.length (k xs.length) := ⟨pos, rfl⟩
  have top := I.address_fit good
  have base : I.l = l xs.length n p := rfl
  have mid : I.r = r xs.length n p := rfl
  have fit : r xs.length n p + xs.length ≤ I.win.hi := by
    have := I.out_eq
    unfold BucketDraw.r
    omega
  have cap : 2^k xs.length ≤ I.win.hi := good.buckets.trans (by omega)
  obtain ⟨v,path,keyed⟩ := a.hash lo sep
    (ParityRows.hash_layout hp le_rfl le_rfl fit cap)
  have keys : I.Keyed v :=
    ⟨keyed.resident.desc, (keyed.keys []).left, (keyed.keys []).right⟩
  have raw := Narrow.resident I good hp (path.runs keys)
  obtain ⟨z,t,steps,limit,⟨answer,cursor⟩,fr,pre⟩ := raw
  have keep := FlexBucket.preserved hp (loaded a) (fr.mono (Narrow.subset I))
  rw [← FlexBucket.emitted_eq p]
  refine ⟨z,t,widen (W := I.win) (V := win p Q xs) rfl (Nat.le_add_right ..) steps,limit,
    ⟨FlexBucket.result_of_answer answer,keep.loaded,?_,?_⟩,fr,pre⟩
  · intro i j
    have := Edge.flat_bound i j
    have high : p ≤ xp xs.length n p := by rw [BucketDraw.xp_eq]; omega
    refine (keep.high _ (by omega) (.inl ?_)).trans (a.result.words i j)
    change _ < xp xs.length n p + xs.length*n
    omega
  · change (request p Q φ xs).K ≤ Q → z 20 = ((out xs.length n p + 2*(request p Q φ xs).K : ℕ) : ℤ) at cursor
    rw [FlexBucket.K_eq_length] at cursor
    intro ok
    rw [frontier, emitted, ite_eq_left ok]
    exact cursor ok

/-- A single deterministic library judgement after the 50-instruction
random prefix. Its witness includes the exact duration and write prefix. -/
theorem suffix_run (pos : 0 < xs.length) (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (d : Ready b p Q xs φ m) :
    Runs (win p Q xs) suffix m (tailFuel xs.length n (emitted Q φ xs))
      (tailWrites p Q xs φ) (Output p Q xs φ) := by
  have wide : ParityRows.width xs.length n (ParityRows.magnitudeWidth xs.get) ≤
      ((win p Q xs).env 0).width :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..) |>.trans (Nat.le_add_right ..)
  have first := ParityRows.prepare_run d lo sep (fits_rows pos) (ParityRows.fits xs.get) wide
  apply first.1.seq
  exact fun _ _ a => worker pos lo sep a

#print axioms Narrow.bothSort_run
#print axioms Narrow.resident
#print axioms worker
#print axioms suffix_run

end CVPRelease.BucketJoint
