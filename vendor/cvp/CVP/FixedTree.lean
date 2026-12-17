module

public import CVP.MatchingKeys
public import CVP.BurstStream
public import CVP.SlotPrefix
import Mathlib.Data.List.OfFn

/-!
# Online fixed-slot pairing with a fine-key root

Each input runs the routed middle transitions before touching a single
root bin. Only the remaining portion of its opposite stack is read.
The unbounded stream and its bursts serve as specifications of this
stopped execution, including the exact number of slots inspected.
-/

@[expose] public section
namespace CVP.FixedTree
open PairStream FineRoot PairMoments

variable {α κ ι : Type*} {m : ℕ}

structure State (m : ℕ) (α κ ι : Type*) where
  middle : Middle m α κ
  bins : RootKey m κ → Bin α ι

def start : State m α κ ι := ⟨fun _ => .vacant, fun _ => emptyBin⟩

variable [DecidableEq κ] [DecidableEq ι] (R : Rules α κ) (fine : α → ι)

/-- The key at level zero of R is the coarse key. Fine keys are local
to the group, the coarse key and the side. -/
def push (limit : List α → List α) (s : State m α κ ι) (x : Record m α) :
    State m α κ ι × List (Edge m α κ) :=
  let p := climb R x.rootDigit x.inner x.value s.middle
  match p.2 with
  | none => (⟨p.1, s.bins⟩, [])
  | some a =>
    let z := keyed (offer fine limit) s.bins a
    (⟨p.1,z.1⟩,z.2)

theorem factor (s : State m α κ ι) (xs : List (Record m α)) :
    run (push R fine id) s xs =
      let a := run (rise R) s.middle xs
      let b := run (keyed (offer fine id)) s.bins a.2
      (⟨a.1,b.1⟩,b.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : (climb R x.rootDigit x.inner x.value s.middle).2 <;>
      simp only [run, push, rise, h, Option.toList, List.nil_append, List.cons_append, ih]

def arrivals (xs : List (Record m α)) (k : RootKey m κ) : Bucket α :=
  split (atKey k (run (rise R) initial.slots xs).2)

def edges (xs : List (Record m α)) := (run (push R fine id) start xs).2

/-- An exact multiset equality per group and coarse key. The witnesses
are the earliest payloads at their fine keys, with no deduplication by value. -/
theorem bin_exact (xs : List (Record m α)) (k : RootKey m κ) :
    (atKey k (edges R fine xs)).Perm
      ((firsts fine (arrivals R xs k).left).product (firsts fine (arrivals R xs k).right)) := by
  rw [edges,factor]
  have eq := congrArg Prod.snd
    (run_keyed (offer fine id) (fun _ => emptyBin) k (run (rise R) initial.slots xs).2)
  dsimp only at eq
  have h := kept_pairs fine (atKey k (run (rise R) initial.slots xs).2)
  rw [← eq] at h
  exact h

/-- Every successful root match uses different fine keys on both sides. -/
theorem success_keys (xs : List (Record m α)) (k : RootKey m κ)
    (good : α → α → Prop) [DecidableRel good]
    (matchKey : ∀ a b a' b', good a b → good a' b' → (fine a = fine a' ↔ fine b = fine b')) :
    let out := (atKey k (edges R fine xs)).filter fun p => decide (good p.1 p.2)
    (out.map fun p => fine p.1).Nodup ∧ (out.map fun p => fine p.2).Nodup := by
  intro out
  have eq := (bin_exact R fine xs k).filter (fun p => decide (good p.1 p.2))
  have h := MatchingKeys.kept_nodup _ _ fine fine good
    (firsts_distinct fine (arrivals R xs k).left)
    (firsts_distinct fine (arrivals R xs k).right) matchKey
  exact ⟨(eq.map (fun p => fine p.1)).nodup_iff.mpr h.1,
    (eq.map (fun p => fine p.2)).nodup_iff.mpr h.2⟩

theorem push_take (q : ℕ) (s : State m α κ ι) (x : Record m α) :
    push R fine (List.take q) s x =
      ((push R fine id s x).1,(push R fine id s x).2.take q) := by
  cases h : (climb R x.rootDigit x.inner x.value s.middle).2 with
  | none => simp [push,h]
  | some a => simp only [push,h,keyed,offer_take,List.map_take]

/-- Zero quota stops before the next read. Each unit of scan is an
emission, so an exhausted quota cannot trigger a scan of the rest. -/
def limited : ℕ → State m α κ ι → List (Record m α) → ℕ × ℕ × List (Edge m α κ)
  | 0, _, _ => (0,0,[])
  | _+1, _, [] => (0,0,[])
  | b+1, s, x :: xs =>
    let p := push R fine (List.take (b+1)) s x
    let r := limited (b+1 - p.2.length) p.1 xs
    (r.1+1,p.2.length+r.2.1,p.2 ++ r.2.2)

def bursts (s : State m α κ ι) : List (Record m α) → List (List (Edge m α κ))
  | [] => []
  | x :: xs =>
    let p := push R fine id s x
    p.2 :: bursts p.1 xs

theorem bursts_spec (s : State m α κ ι) (xs : List (Record m α)) :
    (bursts R fine s xs).flatten = (run (push R fine id) s xs).2 ∧
    (bursts R fine s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => simp [bursts,run]
  | cons x xs ih =>
    obtain ⟨ho,hl⟩ := ih (push R fine id s x).1
    simp only [bursts,List.flatten_cons,run,ho,hl,List.length_cons,and_self]

theorem limited_eq (b : ℕ) (s : State m α κ ι) (xs : List (Record m α)) :
    limited R fine b s xs = BurstStream.run b (bursts R fine s xs) := by
  induction xs generalizing b s with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | zero => rfl
    | succ b => simp only [limited,bursts,BurstStream.run,push_take,ih]

theorem stopped (b : ℕ) (xs : List (Record m α)) :
    let result := limited R fine b start xs
    result.2.2 = (edges R fine xs).take b ∧
    result.2.1 = min b (edges R fine xs).length ∧ result.1 ≤ xs.length ∧
    (b > (edges R fine xs).length → result.1 = xs.length) := by
  rw [limited_eq]
  simpa only [edges,(bursts_spec R fine start xs).1,(bursts_spec R fine start xs).2] using
    BurstStream.run_spec b (bursts R fine start xs)

def outputs (xs : List (Record m α)) := (edges R fine xs).map (emit R)
def capped (b : ℕ) (xs : List (Record m α)) :=
  (limited R fine b start xs).2.2.map (emit R)

theorem capped_eq (b : ℕ) (xs : List (Record m α)) :
    capped R fine b xs = (outputs R fine xs).take b := by
  rw [capped, (stopped R fine b xs).1, List.map_take, outputs]

theorem retained (b : ℕ) {xs ys : List (Record m α)} (h : xs <+: ys)
    (hb : (outputs R fine xs).length ≤ b) :
    outputs R fine xs <+: capped R fine b ys := by
  have hsub : outputs R fine xs <+: outputs R fine ys :=
    (run_prefix (push R fine id) start h).map (emit R)
  obtain ⟨zs,hz⟩ := hsub
  rw [capped_eq,← hz,List.take_append,List.take_of_length_le hb]
  exact List.prefix_append _ _

/-- Finite slots may carry equal values. The permutation acts on slots. -/
def ordered {N : ℕ} (slot : Fin N → Record m α) (π : Equiv.Perm (Fin N)) :=
  List.ofFn fun i => slot (π i)

theorem inspected {N : ℕ} (slot : Fin N → Record m α) (π : Equiv.Perm (Fin N)) (b J : ℕ) :
    let result := limited R fine b start (ordered slot π)
    J * result.1 + result.2.1 ≤ J*N + b := by
  have s := stopped R fine b (ordered slot π)
  have read := s.2.2.1
  rw [ordered,List.length_ofFn] at read
  exact Nat.add_le_add (Nat.mul_le_mul_left _ read) (s.2.1.le.trans (min_le_left ..))

end CVP.FixedTree
