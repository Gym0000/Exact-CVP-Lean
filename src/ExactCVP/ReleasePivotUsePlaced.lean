import ExactCVP.ReleasePivotUseBlock

/-!
# Compositional and placed execution, including the original source scan
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- A real return in arbitrary surrounding text. The certified prefix is
the executed length, possibly shorter than the common upper bound. -/
structure Returned (W : Window) (P : Prog) (s y : RamState) (t : Text)
    (k budget : ℕ) (E : Finset ℕ) (post : Mem → Prop) : Prop where
  placed : GramRAM.Placed W P s y t k E post
  prefixIn : PrefixIn t s.mem k E
  bound : k ≤ budget
  actual : ramRun P k s = PMF.pure y
  during : ∀ j ≤ k, ∀ u ∈ (ramRun P j s).support, SameOutside E s.mem u.mem ∧ u.halted = false
  time : ∀ L, s.pc + (lowered t).size ≤ L →
    y.time ≤ s.time + (1 + 3*(max W.hi L).size + (W.width+(max W.hi L).size+3)^2)*budget
  peak : ∀ L, s.pc + (lowered t).size ≤ L → LinftySVP.Algorithm.WellFormed s →
    y.peak ≤ s.peak + 2*(W.unit L*budget)

variable {W : Window} {P : Prog} {s : RamState} {t : Text} {budget : ℕ}
    {E : Finset ℕ} {post : Mem → Prop}

theorem place (h : Runs W t s.mem budget E post)
    (live : s.halted = false) (here : At P s.pc (fragment ctl (lowered t) s.pc)) :
    ∃ y k, Returned W P s y t k budget E post := by
  obtain ⟨v,k,path,hk,out,fr,pre⟩ := h
  have exactPath : Edge.ExactRun W t s.mem v k E := ⟨path,fr,pre⟩
  obtain ⟨y,ret⟩ := GramRAM.place exactPath out live here
  refine ⟨y,k,ret,pre,hk,ret.run_eq,fun j hj u hu => ⟨ret.frame_at hj hu,ret.live_at hj hu⟩,?_,?_⟩
  · intro L limit
    exact (ret.time_bound limit).trans (Nat.add_le_add_left (Nat.mul_le_mul_left (W.unit L) hk) _)
  · intro L limit wf
    exact (ret.peak_bound limit wf).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (W.unit L) hk)) _)

variable {n p q : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ}
    {l : Layout W (active z)} {u v : Mem}

theorem block_placed (lay : BlockLayout l p n) (h : Header p i s.mem)
    (port : Ports l (input z) s.mem) (st : Stored s.mem l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (wide : pivotWidth z ≤ (W.env 0).width)
    (live : s.halted = false) (here : At P s.pc (fragment ctl (lowered blockText) s.pc)) :
    ∃ y k, Returned W P s y blockText k (blockTicks n) (area p n n) (Materialized l p) :=
  place (block_run lay h port st hz wide) live here

open Pivot.Scan (Loaded footprint)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (writes rowWidth_le)

def sourceText : Text := .seq Pivot.Scan.program blockText

def scanTicks (z : Fin n → ℤ) := 14*n+8 + C5.arithmeticFee (C5.zwidth z)

theorem scan_keep (fr : SameOutside (footprint l.vec l.mat (active z)) u v)
    (x : ℕ) (lo : 99 < x) (hi : x < 256) : v x = u x := by
  have := l.above
  have := l.matrixAbove
  exact fr _ (by simp [Pivot.Scan.footprint,Pivot.Scan.area,writes,show ctl = 256 from rfl]; omega)

theorem Header.after_scan (h : Header p i u)
    (fr : SameOutside (footprint l.vec l.mat (active z)) u v) : Header p i v :=
  ⟨(scan_keep (l := l) fr 200 (by decide) (by decide)).trans h.dim,
   (scan_keep (l := l) fr 201 (by decide) (by decide)).trans h.cut,
   (scan_keep (l := l) fr 202 (by decide) (by decide)).trans h.dst⟩

theorem scan_width (z : Fin n → ℤ) :
    pivotWidth z ≤ requiredWidth n (magnitude z) := rowWidth_le (Pivot.active_le z)

theorem scan_run (load : Loaded l q u)
    (wide : requiredWidth (n-i.val) (magnitude z) ≤ (W.env 0).width) :
    Runs W Pivot.Scan.program u (scanTicks z) (footprint l.vec l.mat (active z))
      (fun v => Ports l (input z) v ∧ Stored v l.mat (C5.completion (input z))) := by
  have hw := Pivot.width_input_le z
  have fee := Pivot.stepBound_input_le z
  rw [Pivot.magnitude_input] at hw fee
  exact (Pivot.Scan.program_run load (hw.trans wide)).mono (Finset.Subset.refl _)
    (Nat.add_le_add_left fee _) (fun _ _ result => result.2)

/-- Start with actual coefficients. No cutoff or completion is supplied.
The scan preserves the three descriptors used by the second text. -/
theorem source_run (lay : BlockLayout l p n) (h : Header p i u) (load : Loaded l q u)
    (hz : z ≠ 0) (wide : requiredWidth (n-i.val) (magnitude z) ≤ (W.env 0).width) :
    Runs W sourceText u (scanTicks z + blockTicks n)
      (footprint l.vec l.mat (active z) ∪ area p n n) (Materialized l p) :=
  (scan_run load wide).seq fun _ fr post =>
    block_run lay (h.after_scan (l := l) fr) post.1 post.2 hz ((scan_width z).trans wide)

theorem source_placed (lay : BlockLayout l p n) (h : Header p i s.mem) (load : Loaded l q s.mem)
    (hz : z ≠ 0) (wide : requiredWidth (n-i.val) (magnitude z) ≤ (W.env 0).width)
    (live : s.halted = false) (here : At P s.pc (fragment ctl (lowered sourceText) s.pc)) :
    ∃ y k, Returned W P s y sourceText k (scanTicks z + blockTicks n)
      (footprint l.vec l.mat (active z) ∪ area p n n) (Materialized l p) :=
  place (source_run lay h load hz wide) live here

theorem source_coinFree : RSA.Machine.Primitives.coinFree (lowered sourceText) = true :=
  coinFree_seq Pivot.program_coinFree block_coinFree

#print axioms sourceText
#print axioms place
#print axioms block_placed
#print axioms source_run
#print axioms source_placed
end CVPRelease.PivotUse
