import ExactCVP.ReleaseMiddlePlaced

/-!
# Per-instruction access schedule

The schedule uses the same effective-address observation as the physical
dictionary scan. A failed test costs three clocks. A taken test brackets
the body with the test and two transfers, then takes its final exit.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

open Slots (Access TraceIn blockAccess observe block_trace trace_done trace_more)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

def exitTest : List Access := [.other,.other,.other]

def taken (body : List Access) : List Access :=
  .other :: (body ++ ([.other,.other] ++ exitTest))

def clearing (p : Bases) : ℕ → List Access
  | 0 => exitTest
  | j+1 => .other :: ([.other,.other,.write (p.tmp+j)] ++ ([.other,.other] ++ clearing p j))

def clearAccess (p : Bases) (u : ℕ) : List Access :=
  [.other,.other,.other] ++ clearing p (2*u)

def inspectAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) : List Access :=
  [.other,.read (p.home+i.val),.other,.read (p.flags+i.val),
   .other,.other,.other,.other,.other,.read (slot p (a.addr i) (side i)),.other,.other]

def tripleAccess (q : ℕ) : List Access :=
  [.write q,.other,.write (q+1),.other,.write (q+2)]

def emitAccess (p : Bases) (n : ℕ) : List Access :=
  List.replicate 13 .other ++ tripleAccess (p.out+3*n)

def partnerAccess (p : Bases) (n : ℕ) : Option (Fin u) → List Access
  | none => exitTest
  | some _ => taken (emitAccess p n)

def claimAccess (p : Bases) (x : Fin u) (b : Bool) : List Access :=
  [.other,.other,.write (slot p x b),.read (slot p x (!b))]

def firstAccess (p : Bases) (n : ℕ) (x : Fin u) (b : Bool) (c : First u) : List Access :=
  claimAccess p x b ++ partnerAccess p n (lane c (!b))

def checkAccess (p : Bases) (n : ℕ) (x : Fin u) (b : Bool) (c : First u) : List Access :=
  match lane c b with
  | none => taken (firstAccess p n x b c)
  | some _ => exitTest

def visitAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (n : ℕ) (i : Fin u) : List Access :=
  inspectAccess p a side i ++ checkAccess p n (a.addr i) (side i) (s (a.addr i))

def roundAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (n : ℕ) (i : Fin u) : List Access :=
  visitAccess p a side s n i ++ [.other,.other]

def remaining (p : Bases) (a : Layout u) (side : Fin u → Bool) :
    Bank u → ℕ → List (Fin u) → List Access
  | _, _, [] => exitTest
  | s, n, i :: is =>
    let t := midStep a side s i
    .other :: (roundAccess p a side s n i ++
      ([.other,.other] ++ remaining p a side t.1 (n+t.2.length) is))

def scanAccess (p : Bases) (a : Layout u) (side : Fin u → Bool) : List Access :=
  [.other,.other,.other,.other] ++ remaining p a side (fun _ => .blank) 0 (List.finRange u)

def schedule (p : Bases) (a : Layout u) (side : Fin u → Bool) :=
  clearAccess p u ++ scanAccess p a side

theorem clearing_length (p : Bases) (j : ℕ) : (clearing p j).length = 6*j+3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [clearing, List.length_cons, List.length_append, List.length_nil, ih]
    omega

theorem clear_length (p : Bases) (u : ℕ) : (clearAccess p u).length = 12*u+6 := by
  simp only [clearAccess, List.length_append, List.length_cons, List.length_nil, clearing_length]
  omega

theorem first_length (p : Bases) (n : ℕ) (x : Fin u) (b : Bool) (c : First u) (i : Fin u) :
    (firstAccess p n x b c).length = 4+(3+21*(burst b i (lane c (!b))).length) := by
  unfold firstAccess
  cases lane c (!b) <;> rfl

theorem check_length (p : Bases) (n : ℕ) (x : Fin u) (b : Bool) (c : First u) (i : Fin u) :
    (checkAccess p n x b c).length =
      3+10*fresh (lane c b)+21*(c.arrive b i).2.length := by
  unfold checkAccess
  cases e : lane c b with
  | some y => rw [arrive_seen e i]; rfl
  | none =>
    rw [arrive_fresh e i]
    change (taken (firstAccess p n x b c)).length = 3+10*1+21*(burst b i (lane c (!b))).length
    simp only [taken, List.length_cons, List.length_append, List.length_nil,
      first_length p n x b c i, show exitTest.length = 3 from rfl]
    omega

theorem visit_length (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (n : ℕ) (i : Fin u) :
    (visitAccess p a side s n i).length = visitCost a side s i := by
  rw [visitAccess, List.length_append, check_length _ _ _ _ _ i]
  rfl

theorem round_length (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (n : ℕ) (i : Fin u) :
    (roundAccess p a side s n i).length = visitCost a side s i + 2 := by
  rw [roundAccess, List.length_append, visit_length]
  rfl

theorem remaining_length (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (n : ℕ) (is : List (Fin u)) :
    (remaining p a side s n is).length = loopCost a side s is := by
  induction is generalizing s n with
  | nil => rfl
  | cons i is ih =>
    simp only [remaining, List.length_cons, List.length_append, List.length_nil, round_length,
      ih, loopCost_cons]
    omega

theorem schedule_length (p : Bases) (a : Layout u) (side : Fin u → Bool) :
    (schedule p a side).length = ticks a side := by
  simp only [schedule, List.length_append, clear_length, scanAccess, List.length_cons,
    List.length_nil, remaining_length, ticks, stores, loopCost, middlePass, List.length_finRange]
  omega

end CVPRelease.Middle
