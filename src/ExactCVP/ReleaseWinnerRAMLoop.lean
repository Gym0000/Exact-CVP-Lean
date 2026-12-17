import ExactCVP.ReleaseWinnerRAMMeter

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

/-! # Bounded conditionals and a forward traversal with a local write set -/

variable {W : Window} {m : Mem} {u t : ℕ} {E : Finset ℕ}

/-- One test on the false path, one body and a final test on the true path.
The two extra transfers on each exit are included in the bound. -/
theorem once {r : Fin 256} {body : Text} {post : Mem → Prop}
    (room : 256 < W.hi) (control : ctl ∈ E) (width : bitCount (m r.val) ≤ (W.env 0).width)
    (stable : ∀ v, post v → post (v.update ctl 1))
    (off : ¬0 < m r.val → post m)
    (on : 0 < m r.val → Costed W body m t E (fun v => post v ∧ v r.val = 0)) :
    Costed W (.whilePos r body) m (t+6) E post := by
  by_cases pos : 0 < m r.val
  · obtain ⟨v, k, path, hk, ⟨hv, zero⟩, fr, pre, meter⟩ := on pos
    have ne : r.val ≠ ctl := by change r.val ≠ 256; omega
    have hz : v.update ctl 1 r.val = 0 := by simp [Finsupp.update_apply, ne, zero]
    have no := not_lt.mpr (le_of_eq hz)
    have small : bitCount (v.update ctl 1 r.val) ≤ (W.env 0).width := by
      rw [hz]
      exact Nat.zero_le _
    exact ⟨_, 1+k+2+3, Steps.whileMore pos room width path (Steps.whileDone no room small),
      by omega, stable _ (stable _ hv), (fr.update control 1).update control 1,
      prefixIn_whileMore pos control path pre (prefixIn_whileDone no control),
      meter_more pos room width path meter (meter_done no room small)⟩
  · exact ⟨_, 3, Steps.whileDone pos room width, by omega, stable _ (off pos),
      (SameOutside.refl E m).update control 1, prefixIn_whileDone pos control,
      meter_done pos room width⟩

theorem start_run (room : 256 < W.hi) (hu : u ≤ W.hi) (rows : m 210 = (u : ℤ)) :
    Costed W (block startOps) m 3 Radix.motion
      (fun v => v 20 = 0 ∧ v 21 = (u : ℤ) ∧ v 23 = 1) := by
  have wu : addrBits u ≤ (W.env 0).width := address_word hu
  have w1 : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [startOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, rows, wu, w1, show bitCount (0 : ℤ) = 0 from rfl]
    omega
  · simp [startOps, writesIn, Named.Op.lower, opWrite, Radix.motion]
  · simp [startOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, rows]

theorem next_run {k j : ℕ} (room : 256 < W.hi) (hk : k < W.hi) (hj : j < W.hi)
    (idx : m 20 = (k : ℤ)) (rem : m 21 = ((j+1 : ℕ) : ℤ)) (unit : m 23 = 1) :
    Costed W (block Radix.nextOps) m 2 Radix.motion
      (fun v => v 20 = ((k+1 : ℕ) : ℤ) ∧ v 21 = (j : ℤ) ∧ v 23 = 1) := by
  have wk : addrBits k ≤ (W.env 0).width := address_word hk.le
  have wj : bitCount ((j : ℤ)+1) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := j+1) hj
  have w1 : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [Radix.nextOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp,
      memoryAddresses, operands, Finsupp.update_apply, idx, rem, unit, wk, wj, w1]
    omega
  · simp [Radix.nextOps, writesIn, Named.Op.lower, opWrite, Radix.motion]
  · simp [Radix.nextOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, idx, rem, unit]

def Avoids (E : Finset ℕ) := 20 ∉ E ∧ 21 ∉ E ∧ 23 ∉ E

/-- A forward ID loop with a data-dependent body footprint. -/
theorem sweep_run {body : Text} (I : ℕ → Mem → Prop)
    (room : 256 < W.hi) (hu : u ≤ W.hi) (rows : m 210 = (u : ℤ)) (avoid : Avoids E)
    (init : I 0 m)
    (stable : ∀ k {s v}, SameOutside Radix.motion s v → I k s → I k v)
    (step : ∀ i : Fin u, ∀ s, s 20 = (i.val : ℤ) → s 23 = 1 → I i.val s →
      Costed W body s t E (I (i.val+1))) :
    Costed W (sweep body) m (sweepTicks u t) (Radix.motion ∪ E) (I u) := by
  let J (j : ℕ) (s : Mem) := I (u-j) s ∧ s 20 = ((u-j : ℕ) : ℤ) ∧ s 21 = (j : ℤ) ∧ s 23 = 1
  have first : Costed W (block startOps) m 3 (Radix.motion ∪ E) (J u) :=
    (start_run room hu rows).mono Finset.subset_union_left le_rfl (by
      intro v fr hv
      simpa [J] using And.intro (stable 0 fr init) hv)
  apply first.seq_same
  intro s _ hs
  have ctrl : ctl ∈ Radix.motion := by simp [Radix.motion]
  have keep : ∀ j v, J j v → J j (v.update ctl 1) := by
    rintro j v ⟨inv, idx, rem, unit⟩
    refine ⟨stable _ ((SameOutside.refl Radix.motion v).update ctrl 1) inv, ?_⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, idx, rem, unit]
  have round : ∀ j v, j < u → J (j+1) v →
      Costed W (.seq body (block Radix.nextOps)) v (t+2) (Radix.motion ∪ E) (J j) := by
    rintro j v hj ⟨inv, idx, rem, unit⟩
    have hk : u-(j+1) < u := by omega
    have succ : u-(j+1)+1 = u-j := by omega
    have result : Costed W body v t E (I (u-j)) := by
      rw [← succ]
      exact step ⟨_, hk⟩ v idx unit inv
    refine (result.mono (F := Radix.motion ∪ E) (next := fun z =>
      I (u-j) z ∧ z 20 = ((u-(j+1) : ℕ) : ℤ) ∧ z 21 = ((j+1 : ℕ) : ℤ) ∧ z 23 = 1)
      Finset.subset_union_right le_rfl ?_).seq_same ?_
    · intro z fr iz
      exact ⟨iz, (fr _ avoid.1).trans idx, (fr _ avoid.2.1).trans rem, (fr _ avoid.2.2).trans unit⟩
    · rintro z _ ⟨iz, ix, left, one⟩
      exact (next_run room (hk.trans_le hu) (hj.trans_le hu) ix left one).mono
        Finset.subset_union_left le_rfl (fun _ fr hv => ⟨stable _ fr iz, succ ▸ hv.1, hv.2⟩)
  exact (Costed.countdown (r := r[21]) room (Finset.mem_union_left _ ctrl) hu hs
    (fun _ _ h => h.2.2.1) keep round).result (fun _ _ h => by simpa using h.1)

#print axioms once
#print axioms sweep_run

end CVPRelease.WinnerRAM
