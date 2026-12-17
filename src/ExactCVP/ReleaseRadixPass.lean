import ExactCVP.ReleaseRadixScan

/-! Refinement of the fixed scans. The representation invariant records the old stream
and the new prefix simultaneously, so an overlapping implementation can use it too. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst p : ℕ} {f : Fin u → ℕ} {m : Memory}

/-- A concrete fetch must return the old ID, even after previous stores. A put
can only touch the next output cell and the six auxiliary registers. -/
structure Medium (w : Window) (src dst p : ℕ) (f : Fin u → ℕ) (xs : List (Fin u))
    (fetch put : Text) (D : List (Fin u) → Memory → Prop) : Prop where
  fit : Fits w src dst p f
  len : xs.length = u
  preserve : ∀ {ys s v}, SameOutside localRegs s v → D ys s → D ys v
  args : ∀ {ys s}, D ys s → Args s src dst u p
  keys : ∀ {ys s}, D ys s → KeysAt s src f
  read : ∀ {ys s k} (hk : k < xs.length), D ys s → s 20 = (k : ℤ) →
    Runs w fetch s 3 auxRegs (fun v => v 24 = (xs[k].val : ℤ))
  write : ∀ {ys s} (i : Fin u), ys.length < u → D ys s → s 22 = (ys.length : ℤ) →
    s 24 = (i.val : ℤ) → Runs w put s 6 (insert (dst+ys.length) auxRegs) (D (ys ++ [i]))

theorem bump_run {k : ℕ} (room : 256 < w.hi) (hk : k < w.hi)
    (count : m 22 = (k : ℤ)) (unit : m 23 = 1) :
    Runs w (block bump) m 2 ({22,27} : Finset ℕ)
      (fun v => v 22 = ((k+1 : ℕ) : ℤ) ∧ v 27 = 0) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [bump, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, count, unit, wk, w1,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [bump, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [bump, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, count, unit]

/-- Charge the failed guard and transfer in both cases, and the back edge on a hit. -/
theorem conditional_run {body : Text} {post : Memory → Prop} {E : Finset ℕ}
    (room : 256 < w.hi) (ctrl : ctl ∈ E) (flag : m 27 = 0 ∨ m 27 = 1)
    (stable : ∀ s, post s → post (s.update ctl 1))
    (off : m 27 = 0 → post m)
    (on : m 27 = 1 → Runs w body m 8 E (fun v => post v ∧ v 27 = 0)) :
    Runs w (.whilePos r[27] body) m 14 E post := by
  have done (s : Memory) (hz : s 27 = 0) (h : post s) :
      Runs w (.whilePos r[27] body) s 3 E post := by
    have no : ¬0 < s (r[27] : Fin 256).val := by simpa using le_of_eq hz
    have wide : bits (s (r[27] : Fin 256).val) ≤ (w.env 0).width := by
      rw [show (r[27] : Fin 256).val = 27 from rfl, hz]
      exact Nat.zero_le _
    exact ⟨_, 3, Steps.whileDone no room wide, le_rfl, stable _ h,
      (SameOutside.refl E s).update ctrl 1, prefixIn_whileDone no ctrl⟩
  rcases flag with h | h
  · exact (done m h (off h)).mono (Finset.Subset.refl _) (by decide) (fun _ _ h => h)
  · obtain ⟨s,k,path,hk,⟨hs,hz⟩,fr,pre⟩ := on h
    obtain ⟨v,j,tail,hj,hv,fr',pre'⟩ := done (s.update ctl 1)
      (by simp [Finsupp.update_apply, show ctl = 256 from rfl, hz]) (stable _ hs)
    have yes : 0 < m (r[27] : Fin 256).val := by change 0 < m 27; omega
    have wide : bits (m (r[27] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 27) ≤ _
      rw [h]
      exact address_word (i := 1) (by omega)
    exact ⟨v, _, Steps.whileMore yes room wide path tail, by omega, hv,
      (fr.update ctrl 1).trans fr', prefixIn_whileMore yes ctrl path pre pre'⟩

variable {xs ys : List (Fin u)} {D : List (Fin u) → Memory → Prop} {fetch put : Text}

def Ready (D : List (Fin u) → Memory → Prop) (ys : List (Fin u)) (s : Memory) :=
  D ys s ∧ s 22 = (ys.length : ℤ)

namespace Medium

variable (h : Medium w src dst p f xs fetch put D)
include h

theorem emit {i : Fin u} (space : ys.length < u) (init : Ready D ys m)
    (id : m 24 = (i.val : ℤ)) (unit : m 23 = 1) :
    Runs w (.seq put (block bump)) m 8 (inner dst u)
      (fun v => Ready D (ys ++ [i]) v ∧ v 27 = 0) := by
  have hd := h.fit.destHigh
  have first := h.write i space init.1 init.2 id
  have sub : ({22,27} : Finset ℕ) ⊆ inner dst u := by
    simp [Finset.insert_subset_iff, inner, auxRegs]
  have localSub : ({22,27} : Finset ℕ) ⊆ localRegs := by
    simp [Finset.insert_subset_iff, mem_local]
  refine (first.mono (slot_inner space) le_rfl (next := fun v =>
    D (ys ++ [i]) v ∧ v 22 = (ys.length : ℤ) ∧ v 23 = 1) ?_).seq_same (j := 2) ?_
  · intro v fr hv
    have ne (a : ℕ) (ha : a < 24) : a ∉ insert (dst+ys.length) auxRegs := by
      simp only [Finset.mem_insert, auxRegs, mem_rg]
      omega
    exact ⟨hv, (fr _ (ne 22 (by decide))).trans init.2, (fr _ (ne 23 (by decide))).trans unit⟩
  · rintro v _ ⟨hv, count, one⟩
    exact (bump_run h.fit.room (space.trans_le h.fit.count) count one).mono sub le_rfl
      (fun _ fr result => ⟨⟨h.preserve (fr.mono localSub) hv, by simpa using result.1⟩, result.2⟩)

theorem choose {i : Fin u} (matchBit : Bool) (init : Ready D ys m)
    (id : m 24 = (i.val : ℤ)) (unit : m 23 = 1) (flag : m 27 = (matchBit.toNat : ℤ))
    (space : matchBit = true → ys.length < u) :
    Runs w (.whilePos r[27] (.seq put (block bump))) m 14 (inner dst u)
      (Ready D (if matchBit then ys ++ [i] else ys)) := by
  apply conditional_run h.fit.room (by simp [inner])
  · cases matchBit <;> simp [flag]
  · rintro s ⟨hs, count⟩
    have fr := (SameOutside.refl localRegs s).update
      (show ctl ∈ localRegs by simp [localRegs]) (1 : ℤ)
    exact ⟨h.preserve fr hs, by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using count⟩
  · intro off
    cases matchBit
    · exact init
    · simp [flag] at off
  · intro on
    cases matchBit
    · simp [flag] at on
    · exact h.emit (space rfl) init id unit

theorem visit_run {k : ℕ} (one : Bool) (hk : k < xs.length) (init : Ready D ys m)
    (idx : m 20 = (k : ℤ)) (unit : m 23 = 1)
    (space : select f p one xs[k] = true → ys.length < u) :
    Runs w (visit fetch put one) m 23 (inner dst u)
      (Ready D (if select f p one xs[k] then ys ++ [xs[k]] else ys)) := by
  let H := fun v => Ready D ys v ∧ v 24 = (xs[k].val : ℤ) ∧ v 23 = 1
  have first : Runs w fetch m 3 (inner dst u) H :=
    (h.read hk init.1 idx).mono (aux_inner dst u) le_rfl (by
      intro v fr id
      exact ⟨⟨h.preserve (fr.mono aux_sub) init.1, (fr _ (by simp [auxRegs])).trans init.2⟩,
        id, (fr _ (by simp [auxRegs])).trans unit⟩)
  apply first.seq_same (j := 20)
  rintro v _ ⟨inv, id, oneReg⟩
  have test := testBit_run one h.fit (h.args inv.1) (h.keys inv.1) id oneReg
  have sub : rg 25 3 ⊆ auxRegs := rg_subset (by decide) (by decide)
  refine (test.mono (sub.trans (aux_inner dst u)) le_rfl
    (next := fun z => H z ∧ z 27 = ((select f p one xs[k]).toNat : ℤ)) ?_).seq_same (j := 14) ?_
  · intro z fr flag
    exact ⟨⟨⟨h.preserve (fr.mono (sub.trans aux_sub)) inv.1, (fr _ (by simp)).trans inv.2⟩,
      (fr _ (by simp)).trans id, (fr _ (by simp)).trans oneReg⟩, flag⟩
  · rintro z _ ⟨⟨hz, id', unit'⟩, flag⟩
    exact h.choose _ hz id' unit' flag space

end Medium

end CVPRelease.Radix
