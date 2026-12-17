import ExactCVP.ReleaseRadixBuffers

/-! In-place representation. A slot already filled holds old + u * new.
The as yet unwritten suffix consists of the original IDs, so storing a
new high digit never requires reading uninitialized memory. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst p k : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {a b : Fin u}

def fetchPacked : Text := block
  [.add r[24] r[201] r[20], .load r[24] r[24], .emod r[24] r[24] r[202]]

def putPacked : Text := block
  [.add r[28] r[201] r[22], .load r[29] r[28], .mul r[24] r[202] r[24],
   .add r[29] r[29] r[24], .store r[28] r[29]]

def unpack : Text := block
  [.add r[28] r[201] r[20], .load r[29] r[28],
   .ediv r[29] r[29] r[202], .store r[28] r[29]]

/-- In-place stable partition of an ID array in register 201. -/
def inPlace : Text := .seq (twoPass fetchPacked putPacked) (sweep unpack)

theorem inPlace_clean : coinFree (lowered inPlace) = true := rfl

/-- Only the in-place implementation needs room for two ID digits per word. -/
def PairFits (w : Window) (u : ℕ) : Prop := u*u ≤ 2^(w.env 0).width

def cell (a b : Fin u) : ℤ := (a.val : ℤ) + (u : ℤ) * (b.val : ℤ)

theorem cell_width (wide : PairFits w u) (a b : Fin u) :
    bits (cell a b) ≤ (w.env 0).width := by
  unfold cell
  rw [← Int.natCast_mul, ← Int.natCast_add]
  apply Nat.size_le.mpr
  have step := Nat.mul_le_mul_left u b.isLt
  rw [Nat.mul_succ] at step
  unfold PairFits at wide
  omega

theorem cell_low (a b : Fin u) : cell a b % (u : ℤ) = (a.val : ℤ) := by
  unfold cell
  rw [← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_emod, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt a.isLt]

theorem cell_high (a b : Fin u) : cell a b / (u : ℤ) = (b.val : ℤ) := by
  unfold cell
  rw [← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_ediv,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt a.isLt), Nat.div_eq_of_lt a.isLt, zero_add]

def slot (a : Fin u) (ys : List (Fin u)) (j : ℕ) : ℤ :=
  if h : j < ys.length then cell a ys[j] else (a.val : ℤ)

structure Packed (src dst p : ℕ) (f : Fin u → ℕ) (xs ys : List (Fin u)) (m : Memory) : Prop where
  data : Input m src dst p f
  slots : ∀ j (hj : j < xs.length), m (dst+j) = slot xs[j] ys j

theorem Packed.read (h : Packed src dst p f xs ys m) (hk : k < xs.length) :
    ∃ z : Fin u, m (dst+k) = cell xs[k] z := by
  rw [h.slots _ hk, slot]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨⟨0, by have := xs[k].isLt; omega⟩, by simp [cell]⟩

theorem Packed.extend (h : Packed src dst p f xs ys m) (fit : Fits w src dst p f)
    (space : ys.length < u) (lt : ys.length < xs.length)
    (fr : SameOutside (insert (dst+ys.length) auxRegs) m s)
    (last : s (dst+ys.length) = cell xs[ys.length] b) :
    Packed src dst p f xs (ys ++ [b]) s := by
  refine ⟨h.data.frame fit (fr.mono (slot_sub space)), ?_⟩
  intro j hj
  by_cases eq : j = ys.length
  · subst j
    simpa [slot] using last
  have hd := fit.destHigh
  rw [fr _ (by simp only [Finset.mem_insert, auxRegs, mem_rg]; omega), h.slots _ hj]
  by_cases smaller : j < ys.length
  · have l : j < (ys ++ [b]).length := by simp; omega
    simp only [slot, smaller, l, List.getElem_append_left smaller]
  · have l : ¬j < (ys ++ [b]).length := by simp; omega
    unfold slot
    rw [dite_eq_right smaller, dite_eq_right l]

theorem fetchPacked_run (fit : Fits w src dst p f) (wide : PairFits w u)
    (args : Args m src dst u p) (hk : k < u) (idx : m 20 = (k : ℤ))
    (value : m (dst+k) = cell a b) :
    Runs w fetchPacked m 3 auxRegs (fun v => v 24 = (a.val : ℤ)) := by
  have room := fit.room
  have dest := fit.destEnd
  have low := fit.destHigh
  have bound : dst+k < w.hi := by omega
  have ptr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have other : dst+k ≠ 24 := by omega
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wu : addressBits u ≤ (w.env 0).width := address_word fit.count
  have wa : bits ((dst : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) bound.le
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, args.dest, args.rows, idx, ptr, other, value,
      wd, wk, wu, wa, cell_width wide]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, auxRegs]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.dest, args.rows,
      idx, ptr, other, value, cell_low]

theorem putPacked_run (fit : Fits w src dst p f) (wide : PairFits w u)
    (args : Args m src dst u p) (hk : k < u) (count : m 22 = (k : ℤ))
    (value : m (dst+k) = (a.val : ℤ)) (id : m 24 = (b.val : ℤ)) :
    Runs w putPacked m 6 (insert (dst+k) auxRegs) (fun v => v (dst+k) = cell a b) := by
  have room := fit.room
  have dest := fit.destEnd
  have low := fit.destHigh
  have bound : dst+k < w.hi := by omega
  have ptr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have other : dst+k ≠ 28 := by omega
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wu : addressBits u ≤ (w.env 0).width := address_word fit.count
  have wa : bits ((dst : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) bound.le
  have wo : addressBits a.val ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits b.val ≤ (w.env 0).width := address_word (by omega)
  have wp : bits ((u : ℤ) * (b.val : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_mul]
    apply Nat.size_le.mpr
    exact (Nat.mul_lt_mul_of_pos_left b.isLt (by omega)).trans_le wide
  have wc : bits ((a.val : ℤ) + (u : ℤ) * (b.val : ℤ)) ≤ (w.env 0).width := cell_width wide a b
  have run : Runs w putPacked m 5 (insert (dst+k) auxRegs)
      (fun v => v (dst+k) = cell a b) := by
    apply Runs.block
    · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
        operands, Finsupp.update_apply, args.dest, args.rows, count, ptr, other, value, id,
        wd, wk, wu, wa, wo, wi, wp, wc]
      omega
    · simp [writesIn, Named.Op.lower, Op.writeAddress, auxRegs, Op.eval,
        Finsupp.update_apply, args.dest, count, ptr]
    · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.dest, args.rows,
        count, ptr, other, value, id, cell]
  exact run.mono (Finset.Subset.refl _) (by decide) (fun _ _ v => v)

theorem packed_medium (fit : Fits w src dst p f) (wide : PairFits w u)
    (len : xs.length = u) :
    Medium w src dst p f xs fetchPacked putPacked (Packed src dst p f xs) := by
  refine ⟨fit, len, ?_, fun h => h.data.args, fun h => h.data.keys, ?_, ?_⟩
  · intro ys s v fr h
    refine ⟨h.data.frame fit (fr.mono (local_sub dst u)), ?_⟩
    intro j hj
    have low := fit.destHigh
    exact (fr _ (by rw [mem_local]; omega)).trans (h.slots j hj)
  · intro ys s j hj h idx
    obtain ⟨z, value⟩ := h.read hj
    exact fetchPacked_run fit wide h.data.args (by omega) idx value
  · intro ys s i space h count id
    have lt : ys.length < xs.length := by omega
    have value := h.slots _ lt
    simp [slot] at value
    exact (putPacked_run fit wide h.data.args space count value id).result
      (fun _ fr hv => h.extend fit space lt fr hv)

end CVPRelease.Radix
