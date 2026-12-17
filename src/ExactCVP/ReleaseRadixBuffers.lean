import ExactCVP.ReleaseRadixTwo

/-! Ordinary ID arrays and the fixed direct and indirect programs. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst p k q : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {xs ys : List (Fin u)}

/-- Descriptor registers and key table, preserved throughout. -/
structure Input (m : Memory) (src dst p : ℕ) (f : Fin u → ℕ) : Prop where
  args : Args m src dst u p
  keys : KeysAt m src f

theorem Input.frame (h : Input m src dst p f) (fit : Fits w src dst p f)
    (fr : SameOutside (writes dst u) m s) : Input s src dst p f := by
  have hd := fit.destHigh
  have reg (a : ℕ) (lo : 200 ≤ a) (hi : a < 205) : s a = m a :=
    fr _ (by rw [mem_writes]; omega)
  refine ⟨⟨(reg 200 (by decide) (by decide)).trans h.args.source,
    (reg 201 (by decide) (by decide)).trans h.args.dest,
    (reg 202 (by decide) (by decide)).trans h.args.rows,
    (reg 203 (by decide) (by decide)).trans h.args.place⟩, ?_⟩
  intro i
  have low := fit.sourceHigh
  have sep := fit.separate
  unfold apart at sep
  exact (fr _ (by rw [mem_writes]; omega)).trans (h.keys i)

def IDs (m : Memory) (dst : ℕ) (xs : List (Fin u)) : Prop :=
  ∀ k (hk : k < xs.length), m (dst+k) = (xs[k].val : ℤ)

theorem ids_iff : IDs m dst xs ↔ WordsAt m dst (encode xs) := by
  constructor
  · rintro h ⟨k, hk⟩
    change m (dst+k) = (encode xs)[k]
    unfold encode at hk ⊢
    rw [List.getElem_map]
    exact h k _
  · intro h k hk
    simpa [encode] using wordsAt_get h k (by simpa [encode])

theorem IDs.keep (h : IDs m dst ys) (hd : 256 < dst)
    (fr : SameOutside localRegs m s) : IDs s dst ys := by
  intro j hj
  exact (fr _ (by rw [mem_local]; omega)).trans (h j hj)

theorem IDs.snoc {i : Fin u} (h : IDs m dst ys) (hd : 256 < dst)
    (fr : SameOutside (insert (dst+ys.length) auxRegs) m s)
    (last : s (dst+ys.length) = (i.val : ℤ)) : IDs s dst (ys ++ [i]) := by
  intro j hj
  by_cases lt : j < ys.length
  · rw [List.getElem_append_left lt]
    exact (fr _ (by simp only [Finset.mem_insert, auxRegs, mem_rg]; omega)).trans (h j lt)
  · have eq : j = ys.length := by simp at hj; omega
    subst j
    simpa using last

theorem slot_sub (hk : k < u) : insert (dst+k) auxRegs ⊆ writes dst u :=
  (slot_inner hk).trans (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))

theorem putID_run {i : Fin u} (fit : Fits w src dst p f) (args : Args m src dst u p)
    (hk : k < u) (count : m 22 = (k : ℤ)) (id : m 24 = (i.val : ℤ)) :
    Runs w putID m 6 (insert (dst+k) auxRegs) (fun v => v (dst+k) = (i.val : ℤ)) := by
  have room := fit.room
  have dest := fit.destEnd
  have hi : dst+k < w.hi := by omega
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((dst : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) hi.le
  have ptr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have run : Runs w putID m 2 (insert (dst+k) auxRegs)
      (fun v => v (dst+k) = (i.val : ℤ)) := by
    apply Runs.block
    · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, args.dest, count, id,
        ptr, wd, wk, wi, wa]
      omega
    · simp [writesIn, Named.Op.lower, Op.writeAddress, auxRegs, Op.eval,
        Finsupp.update_apply, args.dest, count, ptr]
    · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.dest, count, id, ptr]
  exact run.mono (Finset.Subset.refl _) (by decide) (fun _ _ a => a)

theorem fetchDirect_run (room : 256 < w.hi) (hk : k < w.hi) (idx : m 20 = (k : ℤ)) :
    Runs w fetchDirect m 3 auxRegs (fun v => v 24 = (k : ℤ)) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have run : Runs w fetchDirect m 2 auxRegs (fun v => v 24 = (k : ℤ)) := by
    apply Runs.block
    · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, idx, wk, show bits (0 : ℤ) = 0 from rfl]
      omega
    · simp [writesIn, Named.Op.lower, Op.writeAddress, auxRegs]
    · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx]
  exact run.mono (Finset.Subset.refl _) (by decide) (fun _ _ a => a)

/-- A separate stream may share cells with the key table. -/
structure Separate (w : Window) (q dst u : ℕ) : Prop where
  high : 256 < q
  bound : q+u ≤ w.hi
  apartOut : apart q u dst u

def Stream (m : Memory) (q : ℕ) (xs : List (Fin u)) :=
  m 204 = (q : ℤ) ∧ IDs m q xs

theorem Stream.frame (h : Stream m q xs) (sep : Separate w q dst u)
    (len : xs.length = u) (hd : 256 < dst) (fr : SameOutside (writes dst u) m s) :
    Stream s q xs := by
  refine ⟨(fr _ (by rw [mem_writes]; omega)).trans h.1, ?_⟩
  intro j hj
  have high := sep.high
  have out := sep.apartOut
  unfold apart at out
  exact (fr _ (by rw [mem_writes]; omega)).trans (h.2 j hj)

theorem fetchIDs_run (sep : Separate w q dst u) (len : xs.length = u)
    (hk : k < xs.length) (h : Stream m q xs) (idx : m 20 = (k : ℤ)) :
    Runs w fetchIDs m 3 auxRegs (fun v => v 24 = (xs[k].val : ℤ)) := by
  have bound := sep.bound
  have low := sep.high
  have ptr : ((q : ℤ)+(k : ℤ)).toNat = q+k := by omega
  have other : q+k ≠ 24 := by omega
  have wq : addressBits q ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits xs[k].val ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((q : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := q+k) (by omega)
  have run : Runs w fetchIDs m 2 auxRegs (fun v => v 24 = (xs[k].val : ℤ)) := by
    apply Runs.block
    · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
        operands, Finsupp.update_apply, h.1, idx, ptr, other, h.2 k hk, wq, wk, wi, wa]
      omega
    · simp [writesIn, Named.Op.lower, Op.writeAddress, auxRegs]
    · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.1, idx,
        ptr, other, h.2 k hk]
  exact run.mono (Finset.Subset.refl _) (by decide) (fun _ _ a => a)

def Plain (src dst p : ℕ) (f : Fin u → ℕ) (R : Memory → Prop)
    (ys : List (Fin u)) (s : Memory) :=
  Input s src dst p f ∧ R s ∧ IDs s dst ys

theorem plain_medium {R : Memory → Prop} {fetch : Text}
    (fit : Fits w src dst p f) (len : xs.length = u)
    (keep : ∀ {s v}, R s → SameOutside (writes dst u) s v → R v)
    (read : ∀ {s : Memory} {k} (hk : k < xs.length), R s → s 20 = (k : ℤ) →
      Runs w fetch s 3 auxRegs (fun v => v 24 = (xs[k].val : ℤ))) :
    Medium w src dst p f xs fetch putID (Plain src dst p f R) := by
  refine ⟨fit, len, ?_, fun h => h.1.args, fun h => h.1.keys,
    fun hk h => read hk h.2.1, ?_⟩
  · rintro ys s v fr ⟨data, old, arr⟩
    have full := fr.mono (local_sub dst u)
    exact ⟨data.frame fit full, keep old full, arr.keep fit.destHigh fr⟩
  · rintro ys s i space ⟨data, old, arr⟩ count id
    apply (putID_run fit data.args space count id).result
    intro v fr last
    have full := fr.mono (slot_sub space)
    exact ⟨data.frame fit full, keep old full, arr.snoc fit.destHigh fr last⟩

/-- The output is an ordinary contiguous array, reusable immediately as input. -/
structure Result (src dst p : ℕ) (f : Fin u → ℕ) (xs : List (Fin u)) (s : Memory) : Prop where
  output : WordsAt s dst (encode (scatter f p xs))
  split : s 205 = ((bucket f p false xs).length : ℤ)
  saved : Input s src dst p f

theorem direct_run (fit : Fits w src dst p f) (args : Args m src dst u p)
    (keys : KeysAt m src f) :
    Runs w direct m (56*u+15) (writes dst u) (Result src dst p f (List.finRange u)) := by
  have medium := plain_medium (R := fun _ => True) (fetch := fetchDirect)
    (xs := List.finRange u) fit List.length_finRange (fun _ _ => trivial) (by
      intro s k hk _ idx
      have hu : k < u := by simpa using hk
      simpa using fetchDirect_run fit.room (hu.trans_le fit.count) idx)
  exact (medium.run (m := m) ⟨⟨args, keys⟩, trivial, by simp [IDs]⟩).result
    (fun _ _ h => ⟨ids_iff.mp h.1.1.2.2, h.2, h.1.1.1⟩)

theorem indirect_run (fit : Fits w src dst p f) (args : Args m src dst u p)
    (keys : KeysAt m src f) (len : xs.length = u) (sep : Separate w q dst u)
    (ptr : m 204 = (q : ℤ)) (input : WordsAt m q (encode xs)) :
    Runs w indirect m (56*u+15) (writes dst u)
      (fun v => Result src dst p f xs v ∧ WordsAt v q (encode xs) ∧ v 204 = (q : ℤ)) := by
  have medium := plain_medium (R := fun s => Stream s q xs) (fetch := fetchIDs)
    fit len (fun h fr => h.frame sep len fit.destHigh fr) (fun hk => fetchIDs_run sep len hk)
  exact (medium.run (m := m) ⟨⟨args, keys⟩, ⟨ptr, ids_iff.mpr input⟩, by simp [IDs]⟩).result
    (fun _ _ h => ⟨⟨ids_iff.mp h.1.1.2.2, h.2, h.1.1.1⟩, ids_iff.mp h.1.1.2.1.2, h.1.1.2.1.1⟩)

end CVPRelease.Radix
