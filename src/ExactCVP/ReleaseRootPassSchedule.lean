import ExactCVP.ReleaseRootPassPass

/-! Address observations indexed by the remaining chronological suffix. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

open Slots (Access)

def prepAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) : List Access :=
  [.other,.read (p.home+i.val),.other,.read (p.flags+i.val),
   .other,.other,.other,.other,.other,.read (slot p (a.addr i) (!(side i))),.other]

def recordAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) : List Access :=
  [.read (own p a side i),.other,.other,.write (dest p a side i),.other,.write (own p a side i)]

def roundAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u)
    (b n : ℕ) : List Access :=
  prepAccess p a side i ++ (Burst.schedule (partner p a side i) (p.out+3*n)
    (hit a side i b).reads ++ (recordAccess p a side i ++ [.other,.other,.other,.other]))

def remaining (p : Bases) (a : Layout u) (side : Fin u → Bool) :
    ℕ → ℕ → List (Fin u) → List Access
  | 0, _, _ => Middle.exitTest
  | _+1, _, [] => Middle.exitTest
  | b+1, n, i :: is =>
    let t := (hit a side i (b+1)).reads
    .other :: (roundAccess p a side i (b+1) n ++
      ([.other,.other] ++ remaining p a side (b+1-t) (n+t) is))

def schedule (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) :=
  Middle.clearAccess p u ++ (List.replicate 9 Slots.Access.other ++
    remaining p a side B 0 (List.finRange u))

theorem round_length (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u)
    (b n : ℕ) :
    (roundAccess p a side i b n).length = 29+20*(hit a side i b).reads := by
  simp only [roundAccess, List.length_append, Burst.schedule_length, Burst.ticks,
    show (prepAccess p a side i).length = 11 from rfl,
    show (recordAccess p a side i).length = 6 from rfl, List.length_cons, List.length_nil]
  omega

theorem remaining_length (p : Bases) (a : Layout u) (side : Fin u → Bool) (balance : k+j = u)
    (b n : ℕ) : (remaining p a side b n ((List.finRange u).drop k)).length =
      loopCost (tail a side k b) := by
  induction j generalizing k b n with
  | zero =>
    have eq : k = u := by omega
    subst k
    rw [tail_end, List.drop_eq_nil_of_le List.length_finRange.le]
    cases b <;> rfl
  | succ j ih =>
    cases b with
    | zero => rw [tail_zero, remaining]; rfl
    | succ b =>
      have hk : k < u := by omega
      let i : Fin u := ⟨k,hk⟩
      have step := tail_step a side i b
      change tail a side k (b+1) = _ at step
      rw [Middle.suffix_cons hk, remaining, step, loopCost_step]
      simp only [List.length_cons, List.length_append, List.length_nil, round_length,
        ih (by omega : k+1+j = u), i]
      omega

theorem schedule_length (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) :
    (schedule p a side B).length = ticks a side B := by
  have h := remaining_length p a side (Nat.zero_add u) B 0
  rw [List.drop_zero, tail_start] at h
  rw [schedule, List.length_append, Middle.clear_length, List.length_append, List.length_replicate, h]
  unfold ticks loopCost
  omega

/-- Four caller loads per trigger. The other reads are exactly the selected
prefix of the opposite ID row, in increasing address order. -/
theorem round_loads (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b n : ℕ) :
    (roundAccess p a side i b n).filterMap Burst.loadAddress =
      [p.home+i.val,p.flags+i.val,slot p (a.addr i) (!(side i))] ++
      List.range' (partner p a side i) (min b (row a side i).size) ++ [own p a side i] := by
  simp [roundAccess, prepAccess, recordAccess, Burst.schedule_loads, List.filterMap_cons,
    Burst.loadAddress, hit_size]

/-- The own ID store and count update follow the final output store,
including on the last trigger. -/
theorem round_stores (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b n : ℕ) :
    (roundAccess p a side i b n).filterMap Slots.storeAddress =
      List.range' (p.out+3*n) (3*(hit a side i b).reads) ++ [dest p a side i,own p a side i] := by
  simp [roundAccess, prepAccess, recordAccess, Burst.schedule_stores, List.filterMap_cons,
    Slots.storeAddress]

end CVPRelease.RootPass
