import ExactCVP.ReleaseSpineRAMLoop

/-! # Entry from the five physical ports and one destination pointer -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {m n a d b j k l L F : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open LinftySVP.Algorithm.Structured.Op (instruction)

noncomputable def beginMem (u : Memory) : Memory := (u.update 218 0).update 219 1

theorem init_trace (reg : 256 < W.hi) (u : Memory) :
    Trace W {218,219} init u (beginMem u) 2 ∧ Quiet init u 2 := by
  have x := Build.const_run (m := u) (E := {218,219}) r[218] 0 reg
    (by decide) (Nat.zero_le _)
  have y := Build.const_run (m := u.update 218 0) (E := {218,219}) r[219] 1 reg
    (by decide) (WarmTargets.one_width W)
  refine ⟨x.seq y, Quiet.seq (Quiet.atom _ ?_) x.steps (Quiet.atom (.const r[219] 1) ?_)⟩
  all_goals intro q hq; simp [Named.Op.lower, instruction, memoryAddresses]; omega

theorem init_sub (d k : ℕ) : ({218,219} : Finset ℕ) ⊆ writes d k := by
  simp [Finset.insert_subset_iff, mem_writes, mem_bank]

theorem begin_ready (sq : Fin n → ℚ) (s : ℚ) (high : 257 ≤ a)
    (x : Input a 0 C p u) (ptr : u 217 = (d : ℤ)) :
    Ready a d 0 C (Spine.call sq 0 s n) p (beginMem u) := by
  have keep (r : ℕ) (hr : r ≠ 218 ∧ r ≠ 219) : beginMem u r = u r := by
    simp [beginMem, Finsupp.update_apply, hr.1, hr.2]
  refine ⟨⟨(keep _ (by decide)).trans x.rank, (keep _ (by decide)).trans x.base,
    (keep _ (by decide)).trans x.offset, (keep _ (by decide)).trans x.num,
    (keep _ (by decide)).trans x.den, cache_keep x.resident (fun _ lo _ => keep _ (by omega))⟩,
    (keep _ (by decide)).trans ptr, ?_, ?_⟩
  all_goals simp [beginMem, Finsupp.update_apply]

def seedBits (C : Cache n) (p : Fraction) := 3 * inputBits C p

def width (C : Cache n) (p : Fraction) := entryBits C (seedBits C p)

theorem width_eq (C : Cache n) (p : Fraction) :
    width C p = 3*inputBits C p + n*Spine.growth n :=
  NextNorm.entryBits_seed C p

def workspace (a d : ℕ) (C : Cache n) (p : Fraction) := window a d n (width C p)

/-- The output pins down the actual count, cursor and complete sequence,
including the possibly noncanonical first variance. -/
structure Output (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (p : Fraction) (v : Memory) : Prop where
  rows : Stored v d p (plan sq s n)
  cursor : v 217 = (top d (plan sq s n).length : ℤ)
  count : v 218 = ((plan sq s n).length : ℤ)
  off : v 219 = 0
  flag : v 55 = 1
  rank : v 205 = (n : ℤ)
  base : v 210 = (a : ℤ)
  cache : CacheRAM.Materialized a C v

/-- The trace, step count, literal plan and all writes share one witness. -/
structure Complete (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (p : Fraction) (u v : Memory) : Prop where
  chain : Spine.Trace sq n (plan sq s n)
  input : Input a 0 C p u
  pointer : u 217 = (d : ℤ)
  walk : Walk (workspace a d C p) a d sq s C (seedBits C p) 0 p (plan sq s n) (beginMem u) v
  path : Trace (workspace a d C p) (writes d (plan sq s n).length) text u v (fuel sq s C p)
  bound : fuel sq s C p ≤ ticks n (width C p)
  output : Output a d sq s C p v

theorem complete (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (lay : Layout a d n) (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (x : Input a 0 (cache D X y) p u) (ptr : u 217 = (d : ℤ)) :
    ∃ v, Complete a d (gsLengthSq A) s (cache D X y) p u v := by
  let C := cache D X y
  let sq := gsLengthSq A
  let fs := plan sq s n
  let W := workspace a d C p
  have reg : 256 < W.hi := room ..
  obtain ⟨fam, first⟩ := family rep full pos val
  have tr : Spine.Trace sq n fs := Spine.plan_trace le_rfl fam.nonneg pos
  have len : fs.length ≤ n+1 := (Spine.length_plan ..).2
  have hd := Spine.head_plan sq s n
  have ready := begin_ready sq s lay.high x ptr
  obtain ⟨v, history⟩ := walk rep full lay fam tr hd (fun _ h => h)
    (by rw [Nat.zero_add]; exact len) first ready
  have h := history.finish lay.dest reg
  have start := (init_trace reg u).1.mono (init_sub d fs.length)
  have path : Trace W (writes d fs.length) text u v (fuel sq s C p) := start.seq h.path
  obtain ⟨rank, base, mat⟩ := lay.preserved (j := 0)
    (k := fs.length) (by rw [Nat.zero_add]; exact len) x path.frame
  have stop : v 217 = (top d fs.length : ℤ) ∧ v 218 = (fs.length : ℤ) := by
    simpa only [Nat.zero_add] using And.intro h.cursor h.count
  refine ⟨v, tr, x, ptr, history, path, ?_,
    ⟨h.rows, stop.1, stop.2, h.off, h.flag, rank, base, mat⟩⟩
  exact Nat.add_le_add_left
    (h.bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 3)) 2

theorem Complete.runs (h : Complete a d sq s C p u v) :
    Runs (workspace a d C p) text u (ticks n (width C p))
      (writes d (plan sq s n).length) (Output a d sq s C p) :=
  ⟨v, _, h.path.steps, h.bound, h.output, h.path.frame, h.path.writes⟩

/-- The public resource reservation can be fixed from the original rank
alone, without inspecting any of the mathematical cuts. -/
theorem writes_mono (d : ℕ) (le : j ≤ k) : writes d j ⊆ writes d k :=
  Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (Nat.mul_le_mul_left 6 le))

theorem runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (lay : Layout a d n) (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (x : Input a 0 (cache D X y) p u) (ptr : u 217 = (d : ℤ)) :
    let C := cache D X y
    Runs (workspace a d C p) text u (ticks n (width C p))
      (writes d (n+1)) (Output a d (gsLengthSq A) s C p) := by
  obtain ⟨_, h⟩ := complete rep full lay pos val x ptr
  exact h.runs.mono (writes_mono d (Spine.length_plan ..).2) le_rfl (fun _ _ out => out)

#print axioms seedBits
#print axioms width
#print axioms workspace
#print axioms complete
#print axioms runs

end CVPRelease.SpineRAM
