import ExactCVP.ReleaseBranchSafety

/-! # Exact instruction counts and arithmetic safety of the branch -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

variable {W : Window} {m : Memory} {n : ℕ} {c : Schedule}

/-- A satisfied comparison falls through to a control transfer. A failed
one takes the jump to the flag clear. -/
def testTicks (x y : ℕ) : ℕ := if x ≤ y then 4 else 3

def checkTicks (c : Schedule) (n : ℕ) : ℕ :=
  testTicks 4 n + (testTicks 28 (logarithm n) + (testTicks 8 (pad n) +
    (testTicks (8 * (height n + 1)) (cold c n) +
     testTicks ((2 * height n + 1) * height n + 4) (pad n))))

/-- The data-dependent return time in physical instructions. -/
def exactTicks (c : Schedule) (n : ℕ) : ℕ :=
  if n = 0 then 4 else 34 + 7 * logarithm n + checkTicks c n

theorem exactTicks_accept (pass : Regime.main c n = true) :
    exactTicks c n = 54 + 7 * logarithm n := by
  obtain ⟨a, b, d, e, f⟩ := (main_iff c n).mp pass
  simp only [exactTicks, checkTicks, testTicks, ite_eq_right (by omega : n ≠ 0),
    ite_eq_left a, ite_eq_left b, ite_eq_left d, ite_eq_left e, ite_eq_left f]
  omega

private theorem loop_checked {x k : ℕ} (size : x.size = k) (input : m 20 = (x : ℤ)) :
    ∃ u, Checked (.whilePos r[20] (block Setup.halveOps)) m u (7*k+3) := by
  induction k generalizing x m with
  | zero =>
    have xz : x = 0 := by
      by_contra ne
      have := Nat.size_pos.mpr (Nat.pos_of_ne_zero ne)
      omega
    exact ⟨_, Checked.done (r := r[20]) rfl (by change ¬0 < m 20; omega)⟩
  | succ k ih =>
    have pos : 0 < x := Nat.size_pos.mp (by omega)
    have on : 0 < m 20 := by omega
    have step := Checked.block Setup.halveOps (m := m) (by
      simp [Setup.halveOps, okBlock, direct, readable, Named.Op.lower, Op.instruction, arithmeticOK, Op.eval,
        Finsupp.update_apply, input])
    have next : (x/2).size = k := by have := Setup.size_half pos; omega
    have half : ((evalBlock Setup.halveOps m).update 256 1) 20 = ((x/2 : ℕ) : ℤ) := by
      simp [Setup.halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, input]
    obtain ⟨u, rest⟩ := ih next half
    rw [show 7*(k+1)+3 = 1+4+2+(7*k+3) by omega]
    exact ⟨u, Checked.more (r := r[20]) rfl on step rest⟩

private theorem size_checked {x : ℕ} (input : m 20 = (x : ℤ)) :
    ∃ u, Checked Setup.sizeText m u (1+(7*x.size+3)) := by
  have start := Checked.atom (m := m) (.const r[21] 0) (by simp [Named.Op.lower]) ⟨rfl, trivial⟩
  obtain ⟨u, rest⟩ := loop_checked (m := m.update 21 0) (x := x) rfl
    (by simp [Finsupp.update_apply, input])
  exact ⟨u, start.seq rest⟩

theorem parameters_checked (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (hn : 0 < n) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    ∃ u, Checked parametersText m u (23 + 7 * logarithm n) := by
  rw [width_eq] at wide
  have seed := Checked.block seedOps (m := m) (by
    simp [seedOps, okBlock, direct, readable, Named.Op.lower, Op.instruction, arithmeticOK, Op.eval,
      Finsupp.update_apply, rank]
    omega)
  obtain ⟨_, _, start, fs, _⟩ := seed.certify
    (seed_run room (by omega : n.size + 1 ≤ (W.env 0).width) hn rank)
  obtain ⟨v, counted⟩ := size_checked start
  have big : (2*n-1).size ≤ (W.env 0).width := by
    rw [← log_size]
    have := log_le n
    omega
  obtain ⟨_, _, len, fc, _⟩ := counted.certify (Setup.size_run room (by omega) big start)
  rw [← log_size] at len counted
  have frame := fs.trans (fc.mono counter_subset)
  have rv := (preserved frame (i := 200) le_rfl (by decide)).trans rank
  have qv := (preserved frame (i := 201) (by decide) (by decide)).trans q
  have pads := Checked.block padOps (m := v) (by
    simp [padOps, okBlock, direct, readable, Named.Op.lower, Op.instruction, arithmeticOK, Op.eval,
      Finsupp.update_apply, rv, len, log_pos hn]
    omega)
  let p := evalBlock padOps v
  have heights := Checked.block heightOps (m := p) (by
    simp [heightOps, okBlock, direct, readable, Named.Op.lower, Op.instruction, arithmeticOK])
  let d := evalBlock heightOps p
  have rd : d 200 = (n : ℤ) := by
    simp [d, p, heightOps, padOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, rv]
  have qd : d 201 = (c.q : ℤ) := by
    simp [d, p, heightOps, padOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, qv]
  have divs := Checked.block divisionOps (m := d) (by
    simp [divisionOps, okBlock, direct, readable, Named.Op.lower, Op.instruction, arithmeticOK, Op.eval,
      Finsupp.update_apply, rd, qd, show 0 < c.q by omega]
    constructor <;> positivity)
  rw [show 23 + 7 * logarithm n = 3 + ((1+(7*logarithm n+3)) + (6 + (4 + 6))) by omega]
  exact ⟨_, seed.seq (counted.seq (pads.seq (heights.seq divs)))⟩

private theorem clear_checked (m : Memory) : Checked clearFlag m (m.update 30 0) 1 :=
  Checked.atom (.const r[30] 0) (by simp [Named.Op.lower]) ⟨rfl, trivial⟩

private theorem compare_checked {a b : Fin 256} {x y : ℕ}
    (ha : readable a.val = true) (hb : readable b.val = true)
    (left : m a.val = (x : ℤ)) (right : m b.val = (y : ℤ)) :
    ∃ u, Checked (requireLE a b) m u (testTicks x y) ∧ SameOutside checkWrites m u := by
  let z := m.update 50 (m a.val - m b.val)
  have diff : Checked (.atom (.sub r[50] a b)) m z 1 := by
    have h := Checked.atom (m := m) (.sub r[50] a b) (by simp [Named.Op.lower])
      ⟨by simp [Named.Op.lower, Op.instruction, direct, ha, hb, show readable 50 = true by decide],
        Or.inl rfl⟩
    simpa only [z, Named.Op.lower, bank_address_zero, Op.eval] using h
  have val : z 50 = (x : ℤ) - y := by simp [z, Finsupp.update_apply, left, right]
  have fr : SameOutside checkWrites m z := (SameOutside.refl _ _).update (by decide) _
  unfold testTicks
  split
  · have off : ¬ 0 < z 50 := by omega
    exact ⟨_, diff.seq (Checked.no (r := r[50]) rfl off (Checked.skip z)), fr.update (by decide) _⟩
  · have on : 0 < z 50 := by omega
    exact ⟨_, diff.seq (Checked.yes (r := r[50]) rfl on (clear_checked z)), fr.update (by decide) _⟩

private theorem checks_checked (rank : m 200 = (n : ℤ)) (v : Values c n m) (l : Limits n m) :
    ∃ u, Checked checks m u (checkTicks c n) := by
  obtain ⟨a, ta, fa⟩ := compare_checked (a := r[40]) (b := r[200]) (x := 4) rfl rfl l.rank rank
  obtain ⟨b, tb, fb⟩ := compare_checked (m := a) (a := r[41]) (b := r[31]) (x := 28) rfl rfl
    ((fa 41 (by decide)).trans l.log) ((fa 31 (by decide)).trans v.log)
  have ab := fa.trans fb
  obtain ⟨d, td, fd⟩ := compare_checked (m := b) (a := r[42]) (b := r[32]) (x := 8) rfl rfl
    ((ab 42 (by decide)).trans l.padding) ((ab 32 (by decide)).trans v.padding)
  have abd := ab.trans fd
  obtain ⟨e, te, fe⟩ := compare_checked (m := d) (a := r[43]) (b := r[36]) rfl rfl
    ((abd 43 (by decide)).trans l.cold) ((abd 36 (by decide)).trans v.coldSize)
  have all := abd.trans fe
  obtain ⟨u, tu, _⟩ := compare_checked (m := e) (a := r[44]) (b := r[32]) rfl rfl
    ((all 44 (by decide)).trans l.cutoff) ((all 32 (by decide)).trans v.padding)
  exact ⟨u, ta.seq (tb.seq (td.seq (te.seq tu)))⟩

theorem branch_checked (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    ∃ u, Checked branchText m u (exactTicks c n) := by
  unfold exactTicks
  split
  · have off : ¬ 0 < m 200 := by omega
    exact ⟨_, Checked.no (r := r[200]) rfl off (clear_checked m)⟩
  · have hn : 0 < n := by omega
    have on : 0 < m 200 := by omega
    obtain ⟨p, params⟩ := parameters_checked room wide qmin hn rank q
    obtain ⟨_, _, vals, fp, _⟩ := params.certify (parameters_run room wide qmin hn rank q)
    have lim := Checked.block limitOps (m := p) (by
      simp [limitOps, okBlock, direct, readable, Named.Op.lower, arithmeticOK, Op.instruction])
    have budget : 8*n.size + 21 ≤ (W.env 0).width := by rw [width_eq] at wide; omega
    obtain ⟨_, _, bounds, fl, _⟩ := lim.certify (limits_run room budget vals.level)
    have keep := vals.frame fl (by
      intro i lo hi
      simp only [limitWrites, Finset.mem_insert, Finset.mem_singleton]
      omega)
    have r := (preserved (fp.trans (fl.mono limit_subset)) (i := 200) le_rfl (by decide)).trans rank
    obtain ⟨z, tail⟩ := checks_checked r keep bounds
    rw [show 34 + 7 * logarithm n + checkTicks c n =
      1 + (23 + 7 * logarithm n + (10 + checkTicks c n)) by omega]
    exact ⟨z, Checked.yes (r := r[200]) rfl on (params.seq (lim.seq tail))⟩

/-- The clock here is exact, including in the write prefix. Both the
arithmetic and the charged proof quantify over arbitrary placements. -/
theorem branch_exact (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    ∃ u, Checked branchText m u (exactTicks c n) ∧
      Steps W branchText m u (exactTicks c n) ∧ exactTicks c n ≤ ticks n ∧
      Result c n u ∧ SameOutside writes m u ∧ PrefixIn branchText m (exactTicks c n) writes := by
  obtain ⟨u, path⟩ := branch_checked room wide qmin rank q
  exact ⟨u, path, path.certify (branch_run room wide qmin rank q)⟩

#print axioms exactTicks
#print axioms branch_exact

end CVPRelease.Branch
