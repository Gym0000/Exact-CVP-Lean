import ExactCVP.ReleaseMiddleFirst
import ExactCVP.ReleaseMiddleClear

/-!
# The complete pass

The step count includes both loop exits, all control transfers, and all
writes required to initialize the scratch lanes. The frame is sized by
the actual number of triples, including when that number is zero.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem setup_exact (sp : Space w p u) (rows : m 202 = (u : ℤ)) :
    Exact w (block setup) m 4 regs (fun z => Groups.Position 0 u z ∧ z 22 = 0) := by
  have room := sp.room
  have count := sp.count
  apply Exact.block
  · simp [setup, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rows]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [setup, writesIn, Named.Op.lower, Op.writeAddress, mem_regs]
  · refine ⟨⟨?_,?_,?_⟩,?_⟩ <;>
      simp [setup, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rows]

/-- The memory postcondition refers directly to the supplied chronological pass. -/
structure Result (p : Bases) (a : Layout u) (side : Fin u → Bool) (m : Memory) : Prop where
  saved : Input p a side m
  pos : Groups.Position u 0 m
  ctrl : m ctl = 1
  count : m 22 = ((middlePass a side).out.length : ℤ)
  hits : Hits p (middlePass a side).out m
  cells : Cells p (finalBank a side) m

theorem Result.read (h : Result p a side m) (l : ℕ) (hl : l < (middlePass a side).out.length) :
    let t := (middlePass a side).out[l]
    m (p.out+3*l) = (t.1.val : ℤ) ∧ m (p.out+3*l+1) = (t.2.1.val : ℤ) ∧
      m (p.out+3*l+2) = (t.2.2.val : ℤ) :=
  h.hits l hl

theorem Result.first (h : Result p a side m) (x : Fin u) (b : Bool) :
    m (slot p x b) = (encode (earliest a side x b) : ℤ) := by
  rw [h.cells, final_lane]

def footprint (p : Bases) (a : Layout u) (side : Fin u → Bool) :=
  writes p u (middlePass a side).out.length

def scanTicks (a : Layout u) (side : Fin u → Bool) : ℕ :=
  20*u + 10*stores a side + 21*(middlePass a side).out.length + 7

def ticks (a : Layout u) (side : Fin u → Bool) : ℕ :=
  32*u + 10*stores a side + 21*(middlePass a side).out.length + 13

def budget (u : ℕ) : ℕ := 42*u + 21*(u/2) + 13

theorem ticks_le (a : Layout u) (side : Fin u → Bool) : ticks a side ≤ budget u := by
  have := stores_le a side
  have := twice_hits_le a side
  unfold ticks budget
  omega

theorem linear (u : ℕ) : budget u ≤ 53*u+13 := by
  unfold budget
  omega

theorem footprint_sub : footprint p a side ⊆ writes p u u :=
  writes_mono (middlePass_visits a side).2.2

/-- Public scan for the intermediate state after both lanes have been cleared. -/
theorem scan_exact (sp : Space w p u) (data : Input p a side m)
    (blank : Cells (u := u) p (fun _ => .blank) m) :
    Exact w scan m (scanTicks a side) (footprint p a side) (Result p a side) := by
  have cost : scanTicks a side =
      4 + loopCost a side (fun _ => .blank) (List.finRange u) := by
    simp only [scanTicks, loopCost, stores, middlePass, List.length_finRange]
    omega
  rw [cost]
  refine (setup_exact sp data.rows).seq regs_sub ?_
  rintro v fr ⟨pos,zero⟩
  have init : StateAt p a side 0 u (fun _ => .blank) [] v :=
    ⟨data.frame sp (fr.mono regs_sub), pos, ⟨blank.keep sp.tmpHigh fr, zero, by
      intro l hl
      simp at hl⟩, le_rfl⟩
  have path := loop_exact sp (Nat.zero_add u) init
  simp only [List.drop_zero, List.nil_append] at path
  refine path.mono (Finset.Subset.refl _) ?_
  rintro z _ ⟨st,ctrl⟩
  exact ⟨st.data, st.pos, ctrl, st.stored.count, st.stored.hits, st.stored.cells⟩

theorem scan_run (sp : Space w p u) (data : Input p a side m)
    (blank : Cells (u := u) p (fun _ => .blank) m) :
    Runs w scan m (scanTicks a side) (footprint p a side) (Result p a side) :=
  (scan_exact sp data blank).runs

/-- No conditions on the initial contents of scratch, output or volatile registers. -/
theorem middle_exact (sp : Space w p u) (data : Input p a side m) :
    Exact w middle m (ticks a side) (footprint p a side) (Result p a side) := by
  rw [show ticks a side = 12*u+6+scanTicks a side by unfold ticks scanTicks; omega]
  refine (clear_exact sp data).seq Finset.subset_union_left ?_
  rintro v _ ⟨saved,blank⟩
  exact scan_exact sp saved blank

theorem middle_tight (sp : Space w p u) (data : Input p a side m) :
    Runs w middle m (ticks a side) (footprint p a side) (Result p a side) :=
  (middle_exact sp data).runs

/-- Uniform linear step budget with a write prefix bounded by the returned count. -/
theorem middle_run (sp : Space w p u) (data : Input p a side m) :
    Runs w middle m (53*u+13) (footprint p a side) (Result p a side) :=
  (middle_tight sp data).mono (Finset.Subset.refl _) ((ticks_le a side).trans (linear u))
    (fun _ _ r => r)

end CVPRelease.Middle
