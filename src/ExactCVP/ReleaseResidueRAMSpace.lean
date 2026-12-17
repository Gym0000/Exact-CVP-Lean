import ExactCVP.ReleaseResidueRAMFrame

/-! Sparse space at every instruction boundary. Only ten scratch cells
and the n output addresses contribute to the additional storage. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

variable {q : ℕ → LinftySVP.Algorithm.State} {ops : ℕ → LinftySVP.Algorithm.Instr}

theorem writes_card (l : Layout n H src dst) : (writes dst n).card = n+10 := by
  have apart : Disjoint scratch (rg dst n) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_rg] at hb
    exact (l.free _ hb.1 hb.2).1 ha
  rw [writes, Finset.card_union_of_disjoint apart, show scratch.card = 10 by decide]
  simp [rg, Nat.add_comm]

private theorem unchanged {op : LinftySVP.Algorithm.Instr} {a pc : ℕ}
    (h : writeTarget m op ≠ some a) : (op.exec pc m).2 a = m a := by
  cases op <;> simp only [writeTarget, ne_eq, Option.some.injEq] at h <;>
    first | rfl | simp only [FasterSVP.RAM.Instr.exec, Finsupp.update_apply, ite_eq_right (Ne.symm h)]

private theorem sparse {a d : ℕ} {u : LinftySVP.Algorithm.Memory}
    (E : Finset ℕ) (small : ∀ i, u i = m i ∨
      i ∈ E ∧ LinftySVP.Algorithm.addressBits i ≤ a ∧ LinftySVP.Algorithm.bits (u i) ≤ d) :
    LinftySVP.Algorithm.space u ≤ LinftySVP.Algorithm.space m + E.card * (a+d+1) := by
  induction E using Finset.induction_on generalizing u with
  | empty =>
    have eq : u = m := by ext i; simpa using small i
    simp [eq]
  | @insert i E hi ih =>
    have less : LinftySVP.Algorithm.space (u.update i (m i)) ≤
        LinftySVP.Algorithm.space m + E.card * (a+d+1) := by
      apply ih
      intro j
      by_cases eq : j = i
      · simp [eq]
      simpa [Finsupp.update_apply, eq] using small j
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rcases small i with same | ⟨_, addr, word⟩
    · rw [← same, Finsupp.update_self] at less
      omega
    · have add := LinftySVP.Algorithm.space_update_le (u.update i (m i)) i (u i)
      rw [Finsupp.update_idem, Finsupp.update_self] at add
      omega

namespace Execution

variable (f : Execution w P s z p src dst x)
    (tr : Trace P s z (ticks p x) w.hi (dataWidth w) q ops)
include f tr

/-- Every changed cell has a small value. The separate write bound also
covers writes that leave a value unchanged. -/
theorem changed (hj : j ≤ ticks p x) (a : ℕ) :
    (q j).mem a = s.mem a ∨ LinftySVP.Algorithm.bits ((q j).mem a) ≤ 2*dataWidth w + 1 := by
  induction j with
  | zero => rw [tr.start]; exact Or.inl rfl
  | succ j ih =>
    by_cases hit : writeTarget (q j).mem (ops j) = some a
    · exact Or.inr (f.written tr hj hit)
    · have same : (q (j+1)).mem a = (q j).mem a := by
        rw [tr.next j hj]
        exact unchanged (pc := (q j).pc) hit
      rw [same]
      exact ih (by omega)

theorem storage (hj : j ≤ ticks p x) :
    LinftySVP.Algorithm.space (q j).mem ≤ LinftySVP.Algorithm.space s.mem +
      (n+10)*(3*dataWidth w+2) := by
  rw [← writes_card f.bounds.toLayout, show 3*dataWidth w+2 =
    dataWidth w+(2*dataWidth w+1)+1 by omega]
  apply sparse
  intro a
  by_cases hit : a ∈ writes dst n
  · rcases f.changed tr hj a with same | fit
    · exact Or.inl same
    · refine Or.inr ⟨hit, ?_, fit⟩
      have := f.bounds.room
      have := f.bounds.outEnd
      rw [mem_writes] at hit
      exact (Nat.size_le_size (show a ≤ w.hi by omega)).trans
        (show LinftySVP.Algorithm.addressBits w.hi ≤ dataWidth w by unfold dataWidth; omega)
  · exact Or.inl (f.toPlaced.during hj (tr.toPriceTrace.support hj) _ hit)

theorem peak (hj : j ≤ ticks p x) :
    (q j).peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem + (n+10)*(3*dataWidth w+2)) := by
  induction j with
  | zero => rw [tr.start]; exact le_max_left ..
  | succ j ih =>
    have bound := f.storage tr hj
    rw [tr.next j hj] at bound ⊢
    exact max_le (ih (by omega)) (bound.trans (le_max_right ..))

end Execution

#print axioms writes_card
#print axioms Execution.changed
#print axioms Execution.storage
#print axioms Execution.peak

end CVPRelease.ResidueRAM
