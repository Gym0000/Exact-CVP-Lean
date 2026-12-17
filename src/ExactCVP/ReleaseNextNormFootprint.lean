import ExactCVP.ReleaseNextNormPlaced

/-! # A smaller allowed write set for every prefix of a terminal call -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open WindowStep (searchWrites setupWrites)
open RSA.RAM.Lib.Build (Trace)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

/-- Only subtraction and setting the stop flag require destinations in
addition to the search registers. The search already owns 256. -/
def terminalWrites : Finset ℕ := searchWrites ∪ {55,58}

theorem mem_terminal {r : ℕ} : r ∈ terminalWrites ↔
    (20 ≤ r ∧ r ≤ 28) ∨ (30 ≤ r ∧ r ≤ 37) ∨ (40 ≤ r ∧ r ≤ 55) ∨ r = 58 ∨
    (200 ≤ r ∧ r ≤ 204) ∨ (206 ≤ r ∧ r ≤ 209) ∨ (214 ≤ r ∧ r ≤ 216) ∨ r = 256 := by
  simp only [terminalWrites, searchWrites, setupWrites, Finset.mem_union, PickLoop.mem_writes,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem terminal_card : terminalWrites.card = 47 := by
  have sep : Disjoint setupWrites PickLoop.writes := by
    simp only [Finset.disjoint_left, PickLoop.mem_writes, setupWrites,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  have stop : Disjoint searchWrites ({55,58} : Finset ℕ) := by
    simp only [Finset.disjoint_left, searchWrites, Finset.mem_union, PickLoop.mem_writes,
      setupWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [terminalWrites, Finset.card_union_of_disjoint stop, searchWrites,
    Finset.card_union_of_disjoint sep, PickLoop.card_writes, show setupWrites.card = 10 by decide,
    show ({55,58} : Finset ℕ).card = 2 by decide]

private theorem end_trace (l : Room W a h C p H)
    (ans : WindowStep.Chosen a h C p xs s u) (hc : cut xs s n = n-h) :
    ∃ v, Trace W terminalWrites WindowStep.handoff u v 5 ∧ v 55 = 1 := by
  have room := l.layout.room
  have len := ans.answer.source.len
  have lo : u 51 = (cut xs s n : ℤ) := ans.answer.saved.lo
  have w1 : bits (u 204) ≤ (W.env 0).width := by rw [len]; exact address_word l.layout.len
  have w2 : bits (u 51) ≤ (W.env 0).width := by rw [lo, hc]; exact address_word l.layout.len
  have sub := Build.sub_run (m := u) r[58] r[204] r[51] room (E := terminalWrites)
    (by simp [mem_terminal]) w1 w2
  let m := u.update 58 (u 204 - u 51)
  have zero : m 58 = 0 := by simp [m, len, lo, hc]
  have off : ¬0 < m 58 := by omega
  have size : bits (m 58) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
  have stop := Build.const_run (m := m) r[55] 1 room (E := terminalWrites)
    (by simp [mem_terminal]) (WarmTargets.one_width W)
  have tr := sub.seq (stop.ifNonpos (r := r[58]) (a := WindowStep.advance) off room size
    (by simp [mem_terminal, show ctl = 256 from rfl]))
  exact ⟨_, tr, by simp [show ctl = 256 from rfl, Finsupp.update_apply]⟩

/-- Tighten the whole prefix allowance without requiring a clean entry and
without making any assumptions about cells 56, 57 or 59 through 66. -/
theorem terminal_prefix (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n) (high : 257 ≤ a)
    (hh : h ≤ n) (hs : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (x : Input a h (cache D X y) p u)
    (hc : cut (Pick.suffixData (gsLengthSq A) h) s n = n-h) :
    let xs := Pick.suffixData (gsLengthSq A) h
    PrefixIn text u (fuel (cache D X y) h p xs s) terminalWrites := by
  intro xs
  let C := cache D X y
  let W := window a h C p
  have l := WindowStep.tight a h C p
  obtain ⟨v, path, ans, fr, pre⟩ := WindowStep.search_exact l rep full hn high hh hs val x
  have first : Trace W searchWrites WindowStep.search u v (15 + PickLoop.fuel xs s n) :=
    ⟨path, fr, pre⟩
  obtain ⟨w, last, flag⟩ := end_trace l ans hc
  have guard := (stop_trace l.layout.room flag).mono (Finset.empty_subset terminalWrites)
  have all := ((first.mono (show searchWrites ⊆ terminalWrites from Finset.subset_union_left)).seq
    last).seq guard
  have no : ¬ cut xs s n < n-h := not_lt.mpr hc.ge
  rw [fuel, tailFuel, dite_eq_right no, WindowStep.fuel, WindowStep.tailSteps, ite_eq_right no]
  exact all.writes

#print axioms mem_terminal
#print axioms terminal_card
#print axioms terminal_prefix

end CVPRelease.NextNorm
