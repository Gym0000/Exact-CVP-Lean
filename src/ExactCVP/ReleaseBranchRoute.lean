import ExactCVP.ReleaseBranchRun

/-! # Dispatch into live caller code -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m : Memory} {n : ℕ} {c : Schedule}
variable {yes no : Text}

theorem Result.flag_bits (r : Result c n m) :
    bits (m 30) ≤ 1 := by
  rw [r.flag]
  cases Regime.main c n <;> decide

theorem Result.on_iff (r : Result c n m) : 0 < m 30 ↔ Regime.main c n = true := by
  rw [r.flag]
  cases Regime.main c n <;> decide

/-- Composition when the selected arm returns. Each caller proof receives
the initial frame and flag. The accepting proof also receives the seven
values. Only the selected arm is charged and allowed to write. -/
theorem route_run {ky kn : ℕ} {Y N : Finset ℕ} {post : Memory → Prop}
    (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ))
    (accept : Regime.main c n = true → ∀ u, SameOutside writes m u →
      u 30 = 1 → Values c n u → Runs W yes u ky Y post)
    (reject : Regime.main c n = false → ∀ u, SameOutside writes m u →
      u 30 = 0 → Runs W no u kn N (fun z => post (z.update 256 1))) :
    Runs W (routeText yes no) m
      (ticks n + if Regime.main c n then 1 + ky else 1 + kn + 2)
      (writes ∪ if Regime.main c n then Y else N) post := by
  have main := branch_run room wide qmin rank q
  have one : 1 ≤ (W.env 0).width := by rw [width_eq] at wide; omega
  by_cases pass : Regime.main c n = true
  · rw [ite_eq_left pass, ite_eq_left pass]
    apply main.seq
    intro u fr v
    exact take_yes (r := r[30]) room (v.flag_bits.trans one) (v.on_iff.mpr pass)
      (accept pass u fr (v.one_iff.mpr pass) (v.accepted pass))
  · rw [ite_eq_right pass, ite_eq_right pass]
    have fail := Bool.eq_false_iff.mpr pass
    have widen : writes ∪ N = writes ∪ insert 256 N := by
      ext i
      simp only [writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [widen]
    apply main.seq
    intro u fr v
    have r := reject fail u fr (v.zero_iff.mpr fail)
    have h := r.mono (Finset.subset_insert 256 N) le_rfl (next := fun z => post (z.update 256 1))
      (fun _ _ h => h)
    exact take_no (r := r[30]) room (v.flag_bits.trans one) (mt v.on_iff.mp pass)
      (by simp) h (fun _ _ hu => hu)

/-- Dispatch stops at the selected entry PC without any assumption that
the chosen arm returns. The test itself writes no word. Its jump target
is charged even on fallthrough. -/
theorem route_enter {P : Program} {s : State} {L : ℕ}
    (room : 256 < W.hi) (wide : width n c.q ≤ (W.env 0).width)
    (qmin : 100000 ≤ c.q) (rank : s.mem 200 = (n : ℤ)) (q : s.mem 201 = (c.q : ℤ))
    (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered (routeText yes no)) s.pc))
    (limit : s.pc + (lowered (routeText yes no)).size ≤ L) :
    ∃ k z, k ≤ ticks n + 1 ∧ Span W L P s z k ∧ z.halted = false ∧
      Result c n z.mem ∧ SameOutside writes s.mem z.mem ∧ WritePrefix P s k writes ∧
      z.pc = (if Regime.main c n then s.pc + 68 + (lowered no).size + 3
              else s.pc + 68 + 1) ∧
      At P z.pc (fragment ctl (lowered (if Regime.main c n then yes else no)) z.pc) := by
  obtain ⟨u, k, path, budget, val, frame, pre⟩ := branch_run room wide qmin rank q
  obtain ⟨x, mem, pc, running, span⟩ := path s rfl
  change s.pc + ((lowered branchText).size +
    ((lowered yes).size + (lowered no).size + 3)) ≤ L at limit
  have paid := span P live placed.first L (by omega)
  have tail : At P x.pc (fragment ctl (.ifPos 30 (lowered yes) (lowered no)) x.pc) := by
    rw [pc]
    exact placed.second
  obtain ⟨head, fall, _, jump⟩ := Returning.if_parts tail
  have word : bits (x.mem 30) ≤ (W.env 0).width := by
    rw [mem]
    exact val.flag_bits.trans (by rw [width_eq] at wide; omega)
  have guard := Steps.testSpan (w := W) (L := L) (running live) head
    (by omega) (by omega) word
  have prefixHead : WritePrefix P x 1 writes := Build.Trace.first head (by simp [writeTarget])
  let z := testState 30 (x.pc + (lowered no).size + 3) x
  have zm : z.mem = u := mem
  refine ⟨k+1, z, Nat.add_le_add_right budget _, paid.join guard, rfl,
    zm.symm ▸ val, zm.symm ▸ frame,
    writePrefix_append paid.run (pre P s rfl live placed.first) prefixHead, ?_, ?_⟩
  · simp only [z, testState_pc, mem, val.on_iff, pc, code_size]
  · simp only [z, testState_pc, mem, val.on_iff]
    split
    · exact jump
    · exact fall

#print axioms route_run
#print axioms route_enter

end CVPRelease.Branch
