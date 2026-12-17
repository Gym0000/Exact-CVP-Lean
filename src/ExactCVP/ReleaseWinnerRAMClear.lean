import ExactCVP.ReleaseWinnerRAMFrame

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

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

/-! # First pass and the shared indirect key load -/

theorem addr_add {p j : ℕ} (h : p+j ≤ W.hi) :
    bitCount ((p : ℤ) + j) ≤ (W.env 0).width := by
  rw [← Nat.cast_add]
  exact address_word h

theorem one_fit (room : 256 < W.hi) : bitCount (1 : ℤ) ≤ (W.env 0).width :=
  address_word (i := 1) (by omega)

theorem key_run (lay : Layout W B u K) (fit : Fits K w key score) (h : Input B key score m)
    (idx : m 20 = (i.val : ℤ)) :
    Costed W (block keyOps) m 2 {24} (fun z => z 24 = (key i : ℤ)) := by
  have high := lay.keys.high
  have bound := lay.keys.bound
  have ptr : ((B.keys : ℤ)+i.val).toNat = B.keys+i.val := by omega
  have ne : B.keys+i.val ≠ 24 := by omega
  have wp : addrBits B.keys ≤ (W.env 0).width := address_word (by omega)
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.keys) (j := i.val) (by omega)
  have wk : addrBits (key i) ≤ (W.env 0).width :=
    address_word ((fit.keyLt i).le.trans lay.last.count)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [keyOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, idx, h.args.keys, ptr, ne, h.keys i, wp, wi, wa, wk]
    omega
  · simp [keyOps, writesIn, Named.Op.lower, opWrite]
  · simp [keyOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      idx, h.args.keys, ptr, ne, h.keys i]

theorem key_frame (lay : Layout W B u K) (h : Input B key score m)
    (fr : SameOutside {24} m v) : Input B key score v :=
  h.keep lay (fr.mono (Finset.Subset.trans (by simp [mem_aux] : ({24} : Finset ℕ) ⊆ aux)
    (aux_sub ..)))

theorem clear_store (lay : Layout W B u K) (hk : k < K)
    (base : m 213 = (B.last : ℤ)) (word : m 24 = (k : ℤ)) :
    Costed W (block clearOps) m 3 (insert (B.last+k) aux) (fun z => z (B.last+k) = 0) := by
  have high := lay.last.high
  have bound := lay.last.bound
  have ptr : ((B.last : ℤ)+k).toNat = B.last+k := by omega
  have wp : addrBits B.last ≤ (W.env 0).width := address_word (by omega)
  have wk : addrBits k ≤ (W.env 0).width := address_word (by omega)
  have wa := addr_add (W := W) (p := B.last) (j := k) (by omega)
  refine Costed.block _ ?_ ?_ ?_ rfl
  · simp [clearOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, memoryAddresses,
      operands, Finsupp.update_apply, base, word, ptr, wp, wk, wa, show bitCount (0 : ℤ) = 0 from rfl]
    omega
  · simp [clearOps, writesIn, Named.Op.lower, opWrite, evalOp, Finsupp.update_apply,
      base, word, ptr, mem_aux]
  · simp [clearOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, base, word, ptr]

theorem clear_row (lay : Layout W B u K) (fit : Fits K w key score) (h : Input B key score m)
    (idx : m 20 = (i.val : ℤ)) :
    Costed W clearRow m 5 (insert (B.last+key i) aux) (fun z => z (B.last+key i) = 0) := by
  have start := (key_run lay fit h idx).mono (F := insert (B.last+key i) aux)
    (by simp [mem_aux]) le_rfl (fun _ _ a => a)
  apply start.seq_same (j := 3)
  intro v fr read
  have := lay.last.high
  exact clear_store lay (fit.keyLt i) ((fr 213 (by rw [Finset.mem_insert, mem_aux]; omega)).trans
    h.args.last) read

def Cleared (B : Bases) (key : Fin u → ℕ) (j : ℕ) (m : Mem) : Prop :=
  ∀ i, i.val < j → m (B.last+key i) = 0

theorem clear_sub (B : Bases) (fit : Fits K w key score) :
    used B.last key ⊆ tables B K :=
  Finset.Subset.trans (used_sub _ fit)
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)

/-- The induction tracks occurrences, so a repeated key can be cleared again.
No property of the entry contents at any dictionary or output address is used. -/
theorem clear_run (lay : Layout W B u K) (fit : Fits K w key score) (h : Input B key score m) :
    Costed W clear m (sweepTicks u 5) (Radix.motion ∪ (aux ∪ used B.last key))
      (fun v => Input B key score v ∧ ∀ i, v (B.last+key i) = 0) := by
  let I (j : ℕ) (s : Mem) := Input B key score s ∧ Cleared B key j s
  have lo := lay.last.high
  have init : I 0 m := ⟨h, fun _ hlt => (Nat.not_lt_zero _ hlt).elim⟩
  have stable : ∀ j {s v}, SameOutside Radix.motion s v → I j s → I j v := by
    rintro j s v fr ⟨data, done⟩
    exact ⟨data.keep lay (fr.mono (motion_sub ..)), fun r hr =>
      (fr _ (by rw [mem_motion]; omega)).trans (done r hr)⟩
  have step : ∀ i : Fin u, ∀ s, s 20 = (i.val : ℤ) → s 23 = 1 → I i.val s →
      Costed W clearRow s 5 (aux ∪ used B.last key) (I (i.val+1)) := by
    rintro i s idx _ ⟨data, done⟩
    have sub : insert (B.last+key i) aux ⊆ aux ∪ used B.last key :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (used_mem ..), Finset.subset_union_left⟩
    apply (clear_row lay fit data idx).mono sub le_rfl
    intro v fr zero
    refine ⟨data.keep lay ((fr.mono sub).mono (inner_sub (clear_sub B fit))), ?_⟩
    intro r hr
    by_cases eq : key r = key i
    · rw [eq, zero]
    · have ne : r.val ≠ i.val := fun e => eq (congrArg key (Fin.ext e))
      exact (fr _ (by rw [Finset.mem_insert, mem_aux]; omega)).trans (done r (by omega))
  apply (sweep_run I lay.last.room lay.keys.count h.args.rows (avoid_tables lay (clear_sub B fit))
    init stable step).result
  rintro v _ ⟨data, done⟩
  exact ⟨data, fun i => done i i.isLt⟩

#print axioms key_run
#print axioms clear_run

end CVPRelease.WinnerRAM
