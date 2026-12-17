import ExactCVP.ReleaseRootPassClear

/-! End-to-end contract and exact instruction bound for the resident scan. -/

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

/-- All reported output is in the original occurrence ID format. Register 202
returns the number of consumed triggers, 204 the remaining quota, 205 the
next output pointer, and 30 the original length. -/
structure Result (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) (m : Memory) : Prop
    extends Ready p a side B (rootPass a side B).events
      (B-(rootPass a side B).partners) (rootPass a side B).out m where
  ctrl : m ctl = 1

theorem Result.read (h : Result p a side B m) (j : ℕ) (hj : j < (rootPass a side B).out.length) :
    let t := (rootPass a side B).out[j]
    m (p.out+3*j) = (t.1.val : ℤ) ∧ m (p.out+3*j+1) = (t.2.1.val : ℤ) ∧
      m (p.out+3*j+2) = (t.2.2.val : ℤ) := Burst.get_hit h.out hj

theorem Result.stopped (h : Result p a side B m) : m 202 = (u : ℤ) ∨ m 204 = 0 := by
  rcases (rootPass_visits a side B).2.2.2 with eq | eq
  · left
    rw [h.idx,eq]
  · right
    rw [h.quota,eq,Nat.sub_self,Int.natCast_zero]

def footprint (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) :=
  writes p u (rootPass a side B).out.length

theorem footprint_sub : footprint p a side B ⊆ writes p u B := by
  have ⟨_,len,le,_⟩ := rootPass_visits a side B
  exact writes_mono (len ▸ le)

def ticks (a : Layout u) (side : Fin u → Bool) (B : ℕ) :=
  12*u + 32*(rootPass a side B).events + 20*(rootPass a side B).partners + 18

def budget (u B : ℕ) := 44*u + 20*B + 18

theorem ticks_le (a : Layout u) (side : Fin u → Bool) (B : ℕ) :
    ticks a side B ≤ budget u B := by
  have ⟨ev,_,le,_⟩ := rootPass_visits a side B
  unfold ticks budget
  omega

theorem scan_exact (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B m)
    (blank : Cells p a side 0 m) :
    Exact w scan m (6+(3+loopCost (rootPass a side B))) (footprint p a side B)
      (Result p a side B) := by
  have sub : rg 30 3 ∪ {202,205} ⊆ regs := by decide
  refine (setup_exact sp data blank).seq (sub.trans regs_sub) ?_
  intro v _ core
  refine (test_exact sp (Nat.zero_le _) core).seq
    ((by decide : ({33} : Finset ℕ) ⊆ regs).trans regs_sub) ?_
  intro z _ ready
  have path := loop_exact sp r (Nat.zero_add u) ready
  simp only [tail_start, Nat.zero_add, List.nil_append] at path
  exact path.mono (Finset.Subset.refl _) (fun _ _ h => ⟨h.1,h.2⟩)

/-- Exact path with arbitrary dirty counters, ID lanes, output and scratch registers. -/
theorem root_exact (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B m) :
    Exact w root m (ticks a side B) (footprint p a side B) (Result p a side B) := by
  have eq : ticks a side B = 12*u+6+(6+(3+loopCost (rootPass a side B))) := by
    unfold ticks loopCost
    omega
  rw [eq]
  refine (clear_exact sp data).seq (clear_sub.trans Finset.subset_union_left) ?_
  rintro v _ ⟨saved,blank⟩
  exact scan_exact sp r saved blank

theorem ranked_run (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B m) :
    Runs w root m (budget u B) (footprint p a side B) (Result p a side B) :=
  (root_exact sp r data).runs.mono (Finset.Subset.refl _) (ticks_le a side B) (fun _ _ h => h)

/-- Public contract for a resident canonical table. Keys need no machine-width
bound. Only their bounded home words and the side bits are read. -/
theorem root_run (sp : Space w p u B) (data : Input p (byHome f) side B m) :
    Runs w root m (44*u+20*B+18) (footprint p (byHome f) side B)
      (Result p (byHome f) side B) :=
  ranked_run sp (canonical f) data

theorem partition_run {ys : List (Fin u)} (part : Slots.Partition f ys a.home)
    (sp : Space w p u B) (data : Input p a side B m) :
    Runs w root m (budget u B) (footprint p a side B) (Result p a side B) :=
  ranked_run sp (of_partition part) data

end CVPRelease.RootPass
