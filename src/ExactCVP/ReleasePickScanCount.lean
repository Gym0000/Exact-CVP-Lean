import ExactCVP.ReleasePickScanBudget

/-! # Exact steps for passing and failing tests -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open GaussRAM (Counted)
open ExpLoop (Exact)
variable {m b H k j : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem exact_block {ops : Ops} {E : Finset ℕ} {post : Memory → Prop}
    (clean : coinFree (lowered (block ops)) = true)
    (h : Runs W (block ops) u ops.length E post) :
    Exact W (block ops) u ops.length E post :=
  (Counted.of_block ops (Q := fun _ => True) clean trivial).exact_of_runs h

/-- Exact result of the two branch arms, including the nonpositive
arm's mandatory two-instruction transfer. -/
theorem branch_exact (room : 256 < W.hi) (lim : m ≤ W.hi) (hk : k < m)
    (c : Cursor b p k (m-k) u) (wd : bits (u 28) ≤ (W.env 0).width) :
    (u 28 ≤ 0 → Exact W branch u 5 scanWrites (Cursor b p (k+1) (m-(k+1)))) ∧
    (0 < u 28 → Exact W branch u 2 scanWrites (Cursor b p k 0)) := by
  constructor
  · intro pass
    have idx : bits (u 20) ≤ (W.env 0).width := by
      rw [c.index]
      exact address_word (hk.le.trans lim)
    have cnt : bits (u 21) ≤ (W.env 0).width := by
      rw [c.left]
      exact address_word ((Nat.sub_le m k).trans lim)
    have one : bits (u 23) ≤ (W.env 0).width := by
      rw [c.one]
      exact address_word (i := 1) (by omega)
    have inc := Build.add_run (m := u) r[20] r[20] r[23] room (E := scanWrites)
      (by decide) idx one
    let v := u.update 20 (u 20 + u 23)
    have dec := Build.sub_run (m := v) r[21] r[21] r[23] room (E := scanWrites)
      (by decide) (by change bits (v 21) ≤ _; simpa [v, Finsupp.update_apply] using cnt)
      (by change bits (v 23) ≤ _; simpa [v, Finsupp.update_apply] using one)
    have tr := (inc.seq (dec.seq (Build.Trace.skip W scanWrites _))).ifNonpos
      (r := r[28]) (a := .atom (.const r[21] 0)) (not_lt.mpr pass) room wd (by decide)
    obtain ⟨v', fuel, path, _, out, fr, pre⟩ := pass_run room lim hk c wd pass
    have eq : fuel = 5 := Attempt.steps_unique path tr.steps
    subst fuel
    exact ⟨v', path, out, fr, pre⟩
  · intro fail
    have tr := (Build.const_run (m := u) r[21] 0 room (E := scanWrites)
      (by decide) (Nat.zero_le _)).ifPos (r := r[28]) (b := block advanceOps) fail room wd
    obtain ⟨v, fuel, path, _, out, fr, pre⟩ := fail_run room c wd fail
    have eq : fuel = 2 := Attempt.steps_unique path tr.steps
    subst fuel
    exact ⟨v, path, out, fr, pre⟩

def roundSteps (diff : ℤ) : ℕ := 4+(5+if diff ≤ 0 then 5 else 2)

theorem round_exact (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (h : Input a d b p u)
    (r : Fin m) (c : Cursor b p r.val (m-r.val) u) :
    let x := difference b p (a r)
    Exact W body u (roundSteps x) scanWrites
      (if x ≤ 0 then Cursor b p (r.val+1) (m-(r.val+1)) else Cursor b p r.val 0) := by
  intro x
  unfold body roundSteps
  apply (exact_block rfl (address_run l h r c)).seq (Finset.Subset.refl _) (Finset.Subset.refl _)
  rintro v fr ⟨cv, pn, pd⟩
  apply (exact_block rfl (test_run l (h.frame sep fr) fit sep r cv pn pd)).seq
    (Finset.Subset.refl _) (Finset.Subset.refl _)
  rintro z _ ⟨cz, test⟩
  have wd : bits (z 28) ≤ (W.env 0).width := by
    rw [test]
    exact (cross_sizes fit r).2.2.trans l.word
  have br := branch_exact l.room l.len r.isLt cz wd
  by_cases pass : x ≤ 0
  · rw [ite_eq_left pass, ite_eq_left pass]
    exact br.1 (test.trans_le pass)
  · rw [ite_eq_right pass, ite_eq_right pass]
    exact br.2 (lt_of_not_ge pass |>.trans_eq test.symm)

def scanSteps (cut : Fin (m+1)) := 9 + 17*cut.val + if cut.val < m then 14 else 0

theorem loop_exact (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p u) (c : Cursor b p k (m-k) u)
    (count : k+j = (Pick.scan xs b s).val) :
    Exact W loop u (17*j + (if (Pick.scan xs b s).val < m then 14 else 0) + 3)
      scanWrites (Cursor b p (Pick.scan xs b s).val 0) := by
  have ctrl : ctl ∈ scanWrites := by decide
  have off {v : Memory} {i : ℕ} (cv : Cursor b p i 0 v) :
      Exact W loop v 3 scanWrites (Cursor b p i 0) := by
    have stop : ¬0 < v 21 := by rw [cv.left]; omega
    have wd : bits (v 21) ≤ (W.env 0).width := by rw [cv.left]; exact Nat.zero_le _
    exact ⟨_, Steps.whileDone (r := r[21]) stop l.room wd, cv.transfer,
      (SameOutside.refl _ _).update ctrl _, prefixIn_whileDone stop ctrl⟩
  obtain ⟨bound, pass, fail⟩ := scan_spec hx hs b
  induction j generalizing k u with
  | zero =>
    have eq : k = (Pick.scan xs b s).val := count
    subst k
    split
    · rename_i proper
      let r : Fin m := ⟨(Pick.scan xs b s).val, proper⟩
      have one := round_exact l fit sep h r c
      have bad : ¬difference b p (a r) ≤ 0 := not_le.mpr (fail proper)
      simp only [roundSteps, ite_eq_right bad] at one
      obtain ⟨v, step, out, f, pre⟩ := one
      obtain ⟨z, done, cz, g, post⟩ := off out.transfer
      have on : 0 < u 21 := by rw [c.left]; omega
      have wd : bits (u 21) ≤ (W.env 0).width := by
        rw [c.left]
        exact address_word ((Nat.sub_le ..).trans l.len)
      exact ⟨z, Steps.whileMore (r := r[21]) on l.room wd step done, cz,
        (f.update ctrl 1).trans g, prefixIn_whileMore on ctrl step pre post⟩
    · have eq : m-(Pick.scan xs b s).val = 0 := by omega
      rw [eq] at c
      exact off c
  | succ j ih =>
    let r : Fin m := ⟨k, by omega⟩
    have good := pass r (by change k < _; omega)
    have one := round_exact l fit sep h r c
    simp only [roundSteps, ite_eq_left good] at one
    obtain ⟨v, step, out, f, pre⟩ := one
    have next := f.update ctrl 1
    obtain ⟨z, done, cz, g, post⟩ := ih (h.frame sep next) out.transfer (by
      change k+1+j = _
      omega)
    have on : 0 < u 21 := by rw [c.left]; omega
    have wd : bits (u 21) ≤ (W.env 0).width := by
      rw [c.left]
      exact address_word ((Nat.sub_le ..).trans l.len)
    rw [show 17*(j+1) + (if (Pick.scan xs b s).val < m then 14 else 0) + 3 =
      1+14+2+(17*j + (if (Pick.scan xs b s).val < m then 14 else 0) + 3) by omega]
    exact ⟨z, Steps.whileMore (r := r[21]) on l.room wd step done, cz,
      next.trans g, prefixIn_whileMore on ctrl step pre post⟩

theorem scan_exact (l : Layout W d m (scanWidth H)) (fit : scanBits a b p ≤ H)
    (sep : Apart d m scanWrites) (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s)
    (h : Input a d b p u) :
    Exact W scan u (scanSteps (Pick.scan xs b s)) scanWrites
      (Cursor b p (Pick.scan xs b s).val 0) := by
  rw [show scanSteps (Pick.scan xs b s) = 6 + (17*(Pick.scan xs b s).val +
    (if (Pick.scan xs b s).val < m then 14 else 0) + 3) by unfold scanSteps; omega]
  apply (exact_block rfl (start_run l h fit)).seq (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro v f c
  exact loop_exact l fit sep hx hs (h.frame sep f) c (Nat.zero_add _)

#print axioms scanSteps
#print axioms round_exact
#print axioms scan_exact

end CVPRelease.PickScan
