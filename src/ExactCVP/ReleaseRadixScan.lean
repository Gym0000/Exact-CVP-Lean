import ExactCVP.ReleaseRadixCore

/-! A reusable forward sweep with a runtime count, and exact arithmetic for the bit test. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst p : ℕ} {m : Memory} {f : Fin u → ℕ}

theorem start_run (room : 256 < w.hi) (hu : u ≤ w.hi) (rows : m 202 = (u : ℤ)) :
    Runs w (block start) m 3 motion
      (fun v => v 20 = 0 ∧ v 21 = (u : ℤ) ∧ v 23 = 1) := by
  have wu : addressBits u ≤ (w.env 0).width := address_word hu
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [start, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rows, wu, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [start, writesIn, Named.Op.lower, Op.writeAddress, motion]
  · simp [start, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rows]

theorem next_run {k j : ℕ} (room : 256 < w.hi) (hk : k < w.hi) (hj : j < w.hi)
    (idx : m 20 = (k : ℤ)) (rem : m 21 = ((j+1 : ℕ) : ℤ)) (unit : m 23 = 1) :
    Runs w (block nextOps) m 2 motion
      (fun v => v 20 = ((k+1 : ℕ) : ℤ) ∧ v 21 = (j : ℤ) ∧ v 23 = 1) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have wj : bits ((j : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := j+1) hj
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [nextOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, idx, rem, unit, wk, wj, w1]
    omega
  · simp [nextOps, writesIn, Named.Op.lower, Op.writeAddress, motion]
  · simp [nextOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx, rem, unit]

/-- The subroutine receives the index and a unit constant. Its write set excludes the
traversal registers, so the countdown proof is independent of the per-row computation. -/
theorem sweep_run {body : Text} {t : ℕ} (I : ℕ → Memory → Prop)
    (room : 256 < w.hi) (hu : u ≤ w.hi) (hd : 256 < dst) (rows : m 202 = (u : ℤ))
    (init : I 0 m)
    (stable : ∀ k {s v}, SameOutside motion s v → I k s → I k v)
    (step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w body s t (inner dst u) (I (k+1))) :
    Runs w (sweep body) m (3 + (u*((t+2)+3)+3)) (passWrites dst u) (I u) := by
  let J (j : ℕ) (s : Memory) := I (u-j) s ∧ s 20 = ((u-j : ℕ) : ℤ) ∧ s 21 = (j : ℤ) ∧ s 23 = 1
  have first : Runs w (block start) m 3 (passWrites dst u) (J u) :=
    (start_run room hu rows).mono Finset.subset_union_left le_rfl (by
      intro v fr hv
      simpa [J] using And.intro (stable 0 fr init) hv)
  apply first.seq_same
  intro s _ hs
  have ctrl : ctl ∈ motion := by simp [motion]
  have keep : ∀ j v, J j v → J j (v.update ctl 1) := by
    rintro j v ⟨inv, idx, rem, unit⟩
    refine ⟨stable _ ((SameOutside.refl motion v).update ctrl 1) inv, ?_⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, idx, rem, unit]
  have round : ∀ j v, j < u → J (j+1) v →
      Runs w (.seq body (block nextOps)) v (t+2) (passWrites dst u) (J j) := by
    rintro j v hj ⟨inv, idx, rem, unit⟩
    have hk : u-(j+1) < u := by omega
    have succ : u-(j+1)+1 = u-j := by omega
    have result := step _ hk v idx unit inv
    rw [succ] at result
    refine (result.mono (F := passWrites dst u) (next := fun z =>
      I (u-j) z ∧ z 20 = ((u-(j+1) : ℕ) : ℤ) ∧ z 21 = ((j+1 : ℕ) : ℤ) ∧ z 23 = 1)
      Finset.subset_union_right le_rfl ?_).seq_same ?_
    · intro z fr iz
      exact ⟨iz, (fr _ (inner_avoids hd (by decide))).trans idx,
        (fr _ (inner_avoids hd (by decide))).trans rem, (fr _ (inner_avoids hd (by decide))).trans unit⟩
    · rintro z _ ⟨iz, ix, left, one⟩
      exact (next_run room (hk.trans_le hu) (hj.trans_le hu) ix left one).mono
        Finset.subset_union_left le_rfl (fun _ fr hv => ⟨stable _ fr iz, succ ▸ hv.1, hv.2⟩)
  exact (Runs.countdown (r := r[21]) room (Finset.mem_union_left _ ctrl) hu hs
    (fun _ _ h => h.2.2.1) keep round).result (fun _ _ h => by simpa using h.1)

theorem bitOps_run {i : Fin u} (fit : Fits w src dst p f) (args : Args m src dst u p)
    (keys : KeysAt m src f) (id : m 24 = (i.val : ℤ)) :
    Runs w (block bitOps) m 5 (rg 25 3)
      (fun v => v 27 = ((f i / p % 2 : ℕ) : ℤ)) := by
  have room := fit.room
  have bound := fit.sourceEnd
  have low := fit.sourceHigh
  have high : src+i.val < w.hi := by omega
  have ptr : ((src : ℤ)+(i.val : ℤ)).toNat = src+i.val := by omega
  have other (a : ℕ) (ha : a ≤ 256) : src+i.val ≠ a := by omega
  have ws : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((src : ℤ)+(i.val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) high.le
  have wf : addressBits (f i) ≤ (w.env 0).width := fit.keys i
  have wp : addressBits p ≤ (w.env 0).width := fit.divisor
  have wq : bits ((f i : ℤ) / (p : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_ediv]
    exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (fit.keys i)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  apply Runs.block
  · simp [bitOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, args.source, args.place, id,
      ptr, other, keys i, ws, wi, wa, wf, wp, wq, w2]
    omega
  · simp [bitOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [bitOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.source,
      args.place, id, ptr, other, keys i, Int.natCast_emod, Int.natCast_ediv]

theorem testBit_run {i : Fin u} (one : Bool) (fit : Fits w src dst p f)
    (args : Args m src dst u p) (keys : KeysAt m src f) (id : m 24 = (i.val : ℤ))
    (unit : m 23 = 1) :
    Runs w (testBit one) m 6 (rg 25 3)
      (fun v => v 27 = ((select f p one i).toNat : ℤ)) := by
  have room := fit.room
  have bit : f i / p % 2 = 0 ∨ f i / p % 2 = 1 := by omega
  have first := bitOps_run fit args keys id
  refine first.seq_same (j := 1) ?_
  intro v fr flag
  cases one
  · have unit' := (fr 23 (by simp)).trans unit
    have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
    apply Runs.atom
    · simp [Named.Op.lower]
    · rcases bit with h | h <;>
        simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, unit', flag, h,
          w1, show bits (0 : ℤ) = 0 from rfl] <;> omega
    · simp [Named.Op.lower, Op.writeAddress]
    · rcases bit with h | h <;>
        simp [Named.Op.lower, Op.eval, unit', flag, h, select]
  · refine (Runs.skip w v (rg 25 3) (post := fun x => x 27 = ((f i / p % 2 : ℕ) : ℤ)) flag).mono
      (Finset.Subset.refl _) (by decide) ?_
    intro z _ hz
    rcases bit with h | h <;> simp [hz, select, h]

end CVPRelease.Radix
