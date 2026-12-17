module

public import RSA.RAM.Lib.Scalar.Trace
public import RSA.Machine.Primitives.Literal

/-! Load a two-word source and emit a short register list at a caller-supplied base. -/

public section

namespace RSA.RAM.Lib.Scalar

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives

abbrev Reg := Fin 256

theorem dataWidth (w : Window) : w.width ≤ (w.env 0).width := by
  simp [Window.env]
  omega

theorem addressWord {w : Window} {p : ℕ} (h : p ≤ w.hi) :
    bits (p : ℤ) ≤ (w.env 0).width := by
  have hw := Nat.size_le_size h
  change p.size ≤ _
  simp [Window.env, addressBits, FasterSVP.RAM.bitsN]
  omega

@[simp] theorem zeroBits : bits (0 : ℤ) = 0 := rfl
@[simp] theorem oneBits : bits (1 : ℤ) = 1 := rfl
@[simp] theorem negBits (z : ℤ) : bits (-z) = bits z := by simp [bits, FasterSVP.RAM.bits]

private theorem oneFits (w : Window) : bits (1 : ℤ) ≤ (w.env 0).width := by
  simp [Window.env]

theorem not_temp {p : ℕ} (hp : 256 < p) : p ∉ temps := by
  simp [temps]
  omega

theorem wordsAt_pair {m : Memory} {p : ℕ} {x y : ℤ} (h : WordsAt m p [x,y]) :
    m p = x ∧ m (p+1) = y := by
  exact ⟨by simpa using h ⟨0, by simp⟩, by simpa using h ⟨1, by simp⟩⟩

theorem wordsAt_cons {m : Memory} {p : ℕ} {z : ℤ} {zs : List ℤ}
    (head : m p = z) (tail : WordsAt m (p+1) zs) : WordsAt m p (z :: zs) := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => simpa using head
  | succ i =>
    have hi' : i < zs.length := by simpa using hi
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using tail ⟨i, hi'⟩

@[expose] def loadPairOps (ptr first second : Reg) : Ops :=
  [.const r[25] 1, .add r[26] ptr r[25], .load first ptr, .load second r[26]]

theorem loadPair_run {w : Window} {m : Memory} {p : ℕ} {x y : ℤ}
    (ptr first second : Reg) (ptrReg : 200 ≤ ptr.val)
    (firstTemp : first.val ∈ temps) (secondTemp : second.val ∈ temps)
    (firstNe : first.val ≠ 26) (distinct : first.val ≠ second.val)
    (lo : 257 < p) (hi : p+2 ≤ w.hi)
    (mp : m ptr.val = (p : ℤ)) (words : WordsAt m p [x,y])
    (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width) :
    let u := evalBlock (loadPairOps ptr first second) m
    Trace w temps (block (loadPairOps ptr first second)) m u 4 ∧
      u first.val = x ∧ u second.val = y := by
  obtain ⟨xword, yword⟩ := wordsAt_pair words
  have room : 256 < w.hi := by omega
  have p25 : ptr.val ≠ 25 := by omega
  have p26 : ptr.val ≠ 26 := by omega
  have p025 : p ≠ 25 := by omega
  have p026 : p ≠ 26 := by omega
  have p125 : p+1 ≠ 25 := by omega
  have p126 : p+1 ≠ 26 := by omega
  have p1first : p+1 ≠ first.val := by have := first.isLt; omega
  have wp : addressBits p ≤ (w.env 0).width := addressWord (by omega)
  have wp1 : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Int.natCast_add, Int.natCast_one] using
      (addressWord (w := w) (p := p+1) (by omega))
  have idx : ((p : ℤ)+1).toNat = p+1 := by omega
  have safe : safeBlock w (loadPairOps ptr first second) m := by
    simp [loadPairOps, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, mp, xword, yword, p25, p26,
      p025, p026, p125, p126, p1first, Ne.symm firstNe, idx, wx, wy, wp, wp1,
      show 1 ≤ (w.env 0).width from oneFits w, ptr.isLt.trans room,
      first.isLt.trans room, second.isLt.trans room]
    omega
  have writes : writesIn temps (loadPairOps ptr first second) m := by
    have h25 : 25 ∈ temps := by simp [temps]
    have h26 : 26 ∈ temps := by simp [temps]
    simp [loadPairOps, writesIn, Named.Op.lower, bank, Op.writeAddress,
      firstTemp, secondTemp, h25, h26]
  refine ⟨Trace.block _ safe writes, ?_⟩
  simp [loadPairOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    mp, xword, yword, p25, p26, p025, p026, p125, p126, p1first, Ne.symm firstNe, distinct, idx]

@[expose] def storeWordOps (ptr : Reg) (i : ℕ) (src : Reg) : Ops :=
  [.const r[25] (i : ℤ), .add r[26] ptr r[25], .store r[26] src]

@[expose] def emit (ptr : Reg) (i : ℕ) : List Reg → Text
  | [] => .skip
  | r :: rs => .seq (block (storeWordOps ptr i r)) (emit ptr (i+1) rs)

private theorem storeWord_run {w : Window} {m : Memory} {p i : ℕ}
    (ptr src : Reg) (ptrReg : 200 ≤ ptr.val) (r25 : src.val ≠ 25) (r26 : src.val ≠ 26)
    (lo : 257 < p) (hi : p+i < w.hi)
    (mp : m ptr.val = (p : ℤ)) (wx : bits (m src.val) ≤ (w.env 0).width) :
    let u := evalBlock (storeWordOps ptr i src) m
    Trace w ({25,26} ∪ {p+i}) (block (storeWordOps ptr i src)) m u 3 ∧
      u (p+i) = m src.val := by
  have room : 256 < w.hi := by omega
  have p25 : ptr.val ≠ 25 := by omega
  have wp : addressBits p ≤ (w.env 0).width := addressWord (by omega)
  have wi : addressBits i ≤ (w.env 0).width := addressWord (by omega)
  have wpi : bits ((p : ℤ) + (i : ℤ)) ≤ (w.env 0).width := by
    simpa only [Int.natCast_add] using (addressWord (w := w) (p := p+i) hi.le)
  have idx : ((p : ℤ) + (i : ℤ)).toNat = p+i := by omega
  have safe : safeBlock w (storeWordOps ptr i src) m := by
    simp [storeWordOps, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction,
      Op.eval, Finsupp.update_apply, memoryAddresses, operands, mp, p25, r25, r26, idx,
      wp, wi, wpi, wx, ptr.isLt.trans room, src.isLt.trans room, hi,
      show 25 < w.hi by omega, show 26 < w.hi by omega]
  have writes : writesIn ({25,26} ∪ {p+i}) (storeWordOps ptr i src) m := by
    simp [storeWordOps, writesIn, Named.Op.lower, bank, Op.writeAddress, Op.eval,
      Finsupp.update_apply, mp, p25, idx]
  refine ⟨Trace.block _ safe writes, ?_⟩
  simp [storeWordOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    mp, p25, r25, r26, idx]

theorem emit_run {w : Window} {m : Memory} {p i : ℕ} (ptr : Reg) (rs : List Reg)
    (ptrReg : 200 ≤ ptr.val) (dataRegs : ∀ r ∈ rs, r.val ≠ 25 ∧ r.val ≠ 26)
    (lo : 257 < p) (hi : p+i+rs.length ≤ w.hi)
    (mp : m ptr.val = (p : ℤ)) (width : ∀ r ∈ rs, bits (m r.val) ≤ (w.env 0).width) :
    ∃ u, Trace w (temps ∪ rg (p+i) rs.length) (emit ptr i rs) m u (3*rs.length) ∧
      WordsAt u (p+i) (rs.map fun r => m r.val) := by
  induction rs generalizing i m with
  | nil =>
    refine ⟨m, ⟨Steps.skip w m, ?_⟩, ?_⟩
    · intro _ _ _ _ _ j hj
      exact (Nat.not_lt_zero j hj).elim
    · intro j
      exact Fin.elim0 j
  | cons r rs ih =>
    have head := dataRegs r List.mem_cons_self
    obtain ⟨store, value⟩ :=
      storeWord_run (i := i) ptr r ptrReg head.1 head.2 lo (by simp at hi; omega) mp
        (width r List.mem_cons_self)
    have tailRegs (j : Reg) (hj : j ∈ rs) := dataRegs j (List.mem_cons_of_mem _ hj)
    have keep (j : Reg) (h25 : j.val ≠ 25) (h26 : j.val ≠ 26) :
        (evalBlock (storeWordOps ptr i r) m) j.val = m j.val := by
      have ne : j.val ≠ p+i := by have := j.isLt; omega
      exact store.frame j.val (by simp [h25, h26, ne])
    obtain ⟨u, rest, words⟩ := ih tailRegs (i := i+1) (by simp at hi; omega)
      ((keep ptr (by omega) (by omega)).trans mp)
      (fun j hj => by rw [keep j (tailRegs j hj).1 (tailRegs j hj).2]
                      exact width j (List.mem_cons_of_mem _ hj))
    have storeSub : ({25,26} ∪ {p+i} : Finset ℕ) ⊆ temps ∪ rg (p+i) (List.length (r :: rs)) := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with (rfl | rfl) | rfl
      · exact Finset.mem_union_left _ (by simp [temps])
      · exact Finset.mem_union_left _ (by simp [temps])
      · exact Finset.mem_union_right _ (by simp [rg])
    have restSub : temps ∪ rg (p+(i+1)) rs.length ⊆ temps ∪ rg (p+i) (List.length (r :: rs)) := by
      intro a ha
      rcases Finset.mem_union.mp ha with ht | hr
      · exact Finset.mem_union_left _ ht
      · apply Finset.mem_union_right
        simp only [rg, Finset.mem_Ico, List.length_cons] at hr ⊢
        omega
    have count : 3 + 3*rs.length = 3*(r :: rs).length := by simp; omega
    have trace := (store.mono storeSub).seq (rest.mono restSub)
    refine ⟨u, count ▸ trace, wordsAt_cons ?_ ?_⟩
    · exact (rest.frame (p+i) (by simp [rg, not_temp (by omega : 256 < p+i)])).trans value
    · have eq : rs.map (fun j => (evalBlock (storeWordOps ptr i r) m) j.val) =
          rs.map (fun j => m j.val) :=
        List.map_congr_left (fun j hj => keep j (tailRegs j hj).1 (tailRegs j hj).2)
      rwa [eq, ← Nat.add_assoc] at words

end RSA.RAM.Lib.Scalar
