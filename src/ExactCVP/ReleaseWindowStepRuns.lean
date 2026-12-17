import ExactCVP.ReleaseWindowStepCompare

/-! # The terminal branch and the composite charged run -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- The proper arm uses 22 steps after the jump. The stop arm uses one
assignment and the two-instruction forward transfer after its jump. -/
def tailSteps {k : ℕ} (xs : Fin k → ℚ) (s : ℚ) (n : ℕ) :=
  1 + if cut xs s n < k then 23 else 4

def fuel {k : ℕ} (xs : Fin k → ℚ) (s : ℚ) (n : ℕ) :=
  (15 + PickLoop.fuel xs s n) + tailSteps xs s n

def ticks (n h : ℕ) := 15 + PickLoop.ticks (n-h) n + 24

theorem fuel_le (xs : Fin (n-h) → ℚ) (s : ℚ) :
    fuel xs s n ≤ ticks n h := by
  have := PickLoop.fuel_le xs s n
  unfold ticks fuel tailSteps
  split <;> omega

/-- All original-scale outputs plus the exact successor words on the
proper arm and the unchanged pair on the stop arm. -/
structure Output (a h : ℕ) (C : Cache n) (p : Fraction) (xs : Fin (n-h) → ℚ)
    (s : ℚ) (u v : Memory) : Prop where
  chosen : Chosen a h C p xs s v
  result : Result xs s n v
  pair : ∀ ht : cut xs s n < n-h,
    let j : Fin (n-h) := ⟨cut xs s n, ht⟩
    let q := successor p (pivots C h j) C.denominator n (Pick.choose xs s n)
    v 56 = q.num ∧ v 57 = q.den
  skipped : cut xs s n = n-h → v 56 = u 56 ∧ v 57 = u 57

theorem subtract (l : Room W a h C p H) {xs : Fin (n-h) → ℚ}
    (out : Chosen a h C p xs s u) :
    let v := u.update 58 (u 204 - u 51)
    Build.Trace W handoffWrites (.atom (.sub r[58] r[204] r[51])) u v 1 ∧
    (0 < v 58 ↔ cut xs s n < n-h) ∧ bits (v 58) ≤ (W.env 0).width := by
  intro v
  have len := out.answer.source.len
  have lo : u 51 = (cut xs s n : ℤ) := out.answer.saved.lo
  have top := l.layout.len
  have wa : bits (u 204) ≤ (W.env 0).width := by rw [len]; exact address_word top
  have wb : bits (u 51) ≤ (W.env 0).width := by
    rw [lo]
    exact address_word ((cut_le xs s n).trans top)
  have eq : v 58 = ((n-h : ℕ) : ℤ) - cut xs s n := by simp [v, len, lo]
  have bound := cut_le xs s n
  exact ⟨Build.sub_run r[58] r[204] r[51] l.layout.room (by decide) wa wb, by omega,
    (Nat.size_le_size (show (v 58).natAbs ≤ W.hi by omega)).trans (CenterRAM.addrWord le_rfl)⟩

theorem handoff_exact (l : Room W a h (cache D X y) p H)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hs : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (out : Chosen a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s u) :
    let xs := Pick.suffixData (gsLengthSq A) h
    Exact W handoff u (tailSteps xs s n) handoffWrites (Output a h (cache D X y) p xs s u) := by
  intro xs
  let v := u.update 58 (u 204 - u 51)
  obtain ⟨sub, test, wd⟩ := subtract l out
  have top := l.layout.room
  unfold tailSteps
  split
  · rename_i ht
    obtain ⟨z, path, ans, fr, pre⟩ := advance_exact l high (out.frame high sub.frame) ht
    have adv : Build.Trace W handoffWrites advance v z 22 := ⟨path, fr, pre⟩
    have tr := sub.seq (adv.ifPos (r := r[58]) (b := .atom (.const r[55] 1))
      (test.mpr ht) top wd)
    exact ⟨z, tr.steps, ⟨out.frame high tr.frame, proper_result rep full hn hs val ht ans.1 ans.2,
      fun _ => ans.2, fun eq => (ht.ne eq).elim⟩, tr.frame, tr.writes⟩
  · rename_i ht
    have eq : cut xs s n = n-h := le_antisymm (cut_le ..) (Nat.le_of_not_lt ht)
    have one : bits (1 : ℤ) ≤ (W.env 0).width := by
      have := l.word
      change 1 ≤ _
      omega
    have stop := Build.const_run (m := v) r[55] 1 top (E := handoffWrites) (by decide) one
    have tr := sub.seq (stop.ifNonpos (r := r[58]) (a := advance)
      (mt test.mp ht) top wd (by decide))
    refine ⟨_, tr.steps, ⟨out.frame high tr.frame, full_result eq ?_, fun hit => (ht hit).elim,
      fun _ => ?_⟩, tr.frame, tr.writes⟩
    all_goals simp [show ctl = 256 from rfl, v, Finsupp.update_apply]

theorem exact_run (l : Room W a h (cache D X y) p H)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p u) :
    let xs := Pick.suffixData (gsLengthSq A) h
    Exact W text u (fuel xs s n) writes (Output a h (cache D X y) p xs s u) := by
  intro xs
  apply (search_exact l rep full hn high hh hs val x).seq search_sub handoff_sub
  intro v f out
  obtain ⟨z, path, ans, fr, pre⟩ := handoff_exact l rep full hn high hs val out
  refine ⟨z, path, ⟨ans.chosen, ans.result, ans.pair, fun eq => ?_⟩, fr, pre⟩
  obtain ⟨num, den⟩ := ans.skipped eq
  exact ⟨num.trans (f _ (by simp [searchWrites, setupWrites, PickLoop.mem_writes])),
    den.trans (f _ (by simp [searchWrites, setupWrites, PickLoop.mem_writes]))⟩

theorem runs (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p u) :
    Runs (window a h (cache D X y) p) text u (ticks n h) writes
      (Output a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s u) :=
  (exact_run (tight ..) rep full hn high hh hs val x).runs.mono (Finset.Subset.refl _)
    (fuel_le ..) (fun _ _ ans => ans)

#print axioms fuel
#print axioms ticks
#print axioms handoff_exact
#print axioms exact_run
#print axioms runs

end CVPRelease.WindowStep
