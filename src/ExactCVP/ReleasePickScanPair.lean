import ExactCVP.ReleasePickScanThresholds

/-! # Two calls and the natural difference for a single search index -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

def gapWrites : Finset ℕ := {34, 256}

theorem clamp_run {x y : ℕ} (room : 256 < W.hi) (eq : u 34 = (x : ℤ) - y)
    (wd : bits (u 34) ≤ (W.env 0).width) :
    Runs W clamp u 4 gapWrites (fun v => v 34 = ((x-y : ℕ) : ℤ)) := by
  by_cases pos : 0 < u 34
  · have tr := (Build.Trace.skip W gapWrites u).ifPos (r := r[34])
      (b := .atom (.const r[34] 0)) pos room wd
    exact ⟨_, _, tr.steps, by decide, by omega, tr.frame, tr.writes⟩
  · have zero := Build.const_run (m := u) r[34] 0 room (E := gapWrites)
      (by decide) (Nat.zero_le _)
    have tr := zero.ifNonpos (r := r[34]) (a := .skip) pos room wd (by decide)
    refine ⟨_, _, tr.steps, le_rfl, ?_, tr.frame, tr.writes⟩
    change ((u.update 34 0).update 256 1) 34 = _
    simp [Finsupp.update_apply]
    omega

theorem gap_run (room : 256 < W.hi) (top : m ≤ W.hi) (lo hi : Fin (m+1))
    (l : u 33 = (lo.val : ℤ)) (h : u 20 = (hi.val : ℤ)) :
    Runs W gapText u (1+4) pairWrites (fun v =>
      v 33 = (lo.val : ℤ) ∧ v 20 = (hi.val : ℤ) ∧ v 34 = ((hi.val-lo.val : ℕ) : ℤ)) := by
  have wh : bits (u 20) ≤ (W.env 0).width := by
    rw [h]
    exact address_word ((Nat.le_of_lt_succ hi.isLt).trans top)
  have wl : bits (u 33) ≤ (W.env 0).width := by
    rw [l]
    exact address_word ((Nat.le_of_lt_succ lo.isLt).trans top)
  have diff := Build.sub_run (m := u) r[34] r[20] r[33] room (E := gapWrites)
    (by decide) wh wl
  let v := u.update 34 (u 20 - u 33)
  have val : v 34 = (hi.val : ℤ) - lo.val := by simp [v, h, l]
  have wd : bits (v 34) ≤ (W.env 0).width := by
    have mag : (v 34).natAbs ≤ m := by omega
    exact (Nat.size_le_size mag).trans (CenterRAM.addrWord top)
  have first : Runs W (.atom (.sub r[34] r[20] r[33])) u 1 gapWrites (fun w => w = v) :=
    ⟨_, _, diff.steps, le_rfl, rfl, diff.frame, diff.writes⟩
  have path := first.seq_same (j := 4) (next := fun w =>
    w 34 = ((hi.val-lo.val : ℕ) : ℤ)) (by
      rintro _ _ rfl
      exact clamp_run room val wd)
  exact path.mono (by decide) le_rfl fun _ f out =>
    ⟨(f 33 (by decide)).trans l, (f 20 (by decide)).trans h, out⟩

/-- The state after returning can immediately be used again with the same
descriptor and control registers. -/
structure Output {m : ℕ} (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) (u : Memory) : Prop where
  lo : u 33 = ((Pick.lowerCut xs s n i).val : ℤ)
  hi : u 20 = ((Pick.upperCut xs s n i).val : ℤ)
  gap : u 34 = (Pick.gap xs s n i : ℤ)

def visitsCost (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :=
  pairTicks (Pick.visits (Pick.lowerCut xs s n i)) (Pick.visits (Pick.upperCut xs s n i))

theorem visitsCost_le (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :
    visitsCost xs s n i ≤ 34 + 34*m := by
  rw [visitsCost, pairTicks_eq]
  unfold Pick.visits
  omega

/-- No relation between m and n, lower bound on i or ordering of the
pivots is necessary. A zero variance is also supported. -/
theorem pair_run (l : Layout W d m (pairWidth H)) (fit : pairBits a p n i ≤ H)
    (sep : Apart d m pairWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : PairInput a d p n i u) :
    Runs W pair u (visitsCost xs s n i) pairWrites
      (fun v => Output xs s n i v ∧ PairInput a d p n i v) := by
  obtain ⟨lowBits, highBits⟩ := thresholds_fit fit
  have ls : Layout W d m (scanWidth (9*H)) := l
  have apart := sep.sub subset_pair
  unfold pair visitsCost pairTicks
  apply (lower_run l fit sep h).seq_same
  rintro v fv ⟨low, fourthVal⟩
  have hv := h.frame sep fv
  have first := (scan_run ls lowBits apart hx (hs.lower n i) low).mono subset_pair le_rfl
    (next := fun w => w 20 = ((Pick.lowerCut xs s n i).val : ℤ) ∧
      w 31 = (lower p n i).num ∧ w 35 = fourth n)
    (fun _ f out => ⟨out.1, out.2.2.sn, (f 35 (by decide)).trans fourthVal⟩)
  apply first.seq_same
  rintro w fw ⟨cut, num, four⟩
  have hw := hv.frame sep fw
  apply (upper_run l fit sep hw (Pick.lowerCut xs s n i) cut num four).seq_same
  rintro y fy ⟨high, saved⟩
  have hy := hw.frame sep fy
  have second := (scan_run ls highBits apart hx (hs.upper n i) high).mono subset_pair le_rfl
    (next := fun z => z 20 = ((Pick.upperCut xs s n i).val : ℤ) ∧
      z 33 = ((Pick.lowerCut xs s n i).val : ℤ))
    (fun _ f out => ⟨out.1, (f 33 (by decide)).trans saved⟩)
  apply second.seq_same
  rintro z fz ⟨hi, lo⟩
  apply (gap_run l.room l.len (Pick.lowerCut xs s n i) (Pick.upperCut xs s n i) lo hi).result
  rintro _ f ⟨left, right, score⟩
  exact ⟨⟨left, right, score⟩, hy.frame sep (fz.trans f)⟩

#print axioms visitsCost
#print axioms gap_run
#print axioms pair_run

end CVPRelease.PickScan
