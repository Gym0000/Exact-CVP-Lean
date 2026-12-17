import ExactCVP.ReleaseDenomRAMStage

/-! # Saving a possibly live control cell before the copy -/

namespace CVPRelease.DenomRAM.Stage

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open Edge (ExactRun)
open Spec (Basis cvpBits)

variable {W : Window} {m u : Memory} {l r n k : ℕ} {f : Fin (2*l) → ℤ}

theorem Source.keep (h : Source m f) (fr : SameOutside bankWrites m u) : Source u f := by
  refine ⟨fun i => (fr _ ?_).trans (h.atWord i)⟩
  rw [bankWrites, mem_rg]
  omega

theorem Registers.keep (h : Registers m l k) (fr : SameOutside {26,256} m u) :
    Registers u l k :=
  ⟨⟨(fr _ (by decide)).trans h.one, (fr _ (by decide)).trans h.length,
    (fr _ (by decide)).trans h.count, (fr _ (by decide)).trans h.low⟩,
    (fr _ (by decide)).trans h.high, (fr _ (by decide)).trans h.slot⟩

theorem of_save (h : Source m f) (regs : Registers m l (2*l))
    (path : Trace W {26,256} protect m u (saveTicks l))
    (narrow : bits (u 26) ≤ (W.env 0).width)
    (saved : ∀ i : Fin (2*l), 32+i.val = 256 → u 26 = f i) :
    ExactRun W protect m u (saveTicks l) work ∧ Copying W f (2*l) u := by
  have sub : ({26,256} : Finset ℕ) ⊆ work := by decide
  have run := path.mono sub
  refine ⟨⟨run.steps, run.frame, run.writes⟩, regs.keep path.frame, narrow, saved, ?_, ?_⟩
  · intro i ne
    exact (run.frame _ (by rw [mem_work]; omega)).trans (h.atWord i)
  · intro i hi
    omega

/-- Only the taken branch loads address 256. In the short case its old
word may be arbitrarily wide. The test itself is a real signed comparison. -/
theorem protect_exact (room : limit l ≤ W.hi) (h : Source m f)
    (wide : ∀ i, bits (f i) ≤ (W.env 0).width)
    (regs : Registers m l (2*l)) (backup : m 26 = 224)
    (test : m 27 = ((2*l : ℕ) : ℤ) - 224) :
    ∃ u, ExactRun W protect m u (saveTicks l) work ∧ Copying W f (2*l) u := by
  have cap := (layout room).room
  unfold limit dest source at room
  have wt : bits (m 27) ≤ (W.env 0).width := by
    have ab : (m 27).natAbs ≤ W.hi := by omega
    exact address_word ab
  by_cases long : 224 < 2*l
  · let i : Fin (2*l) := ⟨224, long⟩
    have val : m 256 = f i := h.atWord i
    have wa : bits (256 : ℤ) ≤ (W.env 0).width := address_word (i := 256) (by omega)
    have word := wide i
    have load : Trace W {26,256} (.atom (.load ⟨26, by decide⟩ ⟨25, by decide⟩))
        m (m.update 26 (m 256)) 1 := by
      have e : (m 25).toNat = 256 := by rw [regs.slot]; rfl
      have tr := Trace.atom (w := W) (E := {26,256}) (m := m)
        (.load ⟨26, by decide⟩ ⟨25, by decide⟩) (by simp [Named.Op.lower])
        (by
          simp [safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
            regs.slot, wa, val, word]
          omega) (by simp [Named.Op.lower, writeAddress])
      change Trace W _ _ m (m.update 26 (m (m 25).toNat)) _ at tr
      rwa [e] at tr
    have path : Trace W {26,256} protect m (m.update 26 (m 256)) (saveTicks l) := by
      rw [saveTicks, ite_eq_left long]
      exact Trace.ifPos (r := 27) (by change 0 < m 27; omega) cap wt load
    refine ⟨_, of_save h regs path (by rw [Finsupp.update_apply, ite_eq_left rfl, val]; exact word) ?_⟩
    intro j hj
    rw [Finsupp.update_apply, ite_eq_left rfl, ← hj, h.atWord j]
  · have path : Trace W {26,256} protect m (m.update ctl 1) (saveTicks l) := by
      rw [saveTicks, ite_eq_right long]
      exact Trace.ifNonpos (r := 27) (by change ¬ 0 < m 27; omega) cap wt
        (by decide) (Trace.skip ..)
    refine ⟨_, of_save h regs path ?_ (by intro i hi; omega)⟩
    rw [Finsupp.update_apply, ite_eq_right (show 26 ≠ ctl by decide), backup]
    exact address_word (i := 224) (by omega)

theorem start_exact (room : limit (r*n+r) ≤ W.hi) {g : Fin (2*(r*n+r)) → ℤ}
    (h : Source m g) (wide : ∀ i, bits (g i) ≤ (W.env 0).width)
    (height : m 30 = (r : ℤ)) (rank : m 31 = (n : ℤ)) (wn : n.size ≤ W.width) :
    ∃ u, ExactRun W (.seq (.seq (block countOps) (block baseOps)) protect) m u
      (5+5+saveTicks (r*n+r)) work ∧ Copying W g (2*(r*n+r)) u := by
  obtain ⟨a, count, live⟩ := count_exact room height rank wn
  obtain ⟨b, base, regs, backup, test⟩ := base_exact room live
  have init := count.seq base
  obtain ⟨u, save, start⟩ := protect_exact room (h.keep init.frame) wide regs backup test
  exact ⟨u, (init.enlarge Finset.subset_union_left).seq save, start⟩

#print axioms protect_exact
#print axioms start_exact

end CVPRelease.DenomRAM.Stage
