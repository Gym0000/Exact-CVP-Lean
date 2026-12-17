import ExactCVP.ReleaseRadixPacked

/-! Unpacking the in-place stream after its two stable scans. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst p k : ℕ} {f : Fin u → ℕ} {m : Memory}
variable {xs ys : List (Fin u)} {a b : Fin u}

theorem unpack_run (fit : Fits w src dst p f) (wide : PairFits w u)
    (args : Args m src dst u p) (hk : k < u) (idx : m 20 = (k : ℤ))
    (value : m (dst+k) = cell a b) :
    Runs w unpack m 4 (insert (dst+k) auxRegs) (fun v => v (dst+k) = (b.val : ℤ)) := by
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
  have wi : addressBits b.val ≤ (w.env 0).width := address_word (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, args.dest, args.rows, idx, ptr, other, value,
      wd, wk, wu, wa, cell_width wide, cell_high, wi]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress, auxRegs, Op.eval,
      Finsupp.update_apply, args.dest, idx, ptr]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.dest, args.rows,
      idx, ptr, other, value, cell_high]

/-- The suffix after the first k slots still contains paired digits. -/
def Decoding (src dst p : ℕ) (f : Fin u → ℕ) (ys : List (Fin u)) (k : ℕ) (s : Memory) :=
  Input s src dst p f ∧ ∀ j (hj : j < ys.length),
    if j < k then s (dst+j) = (ys[j].val : ℤ) else ∃ a, s (dst+j) = cell a ys[j]

theorem decode_run (fit : Fits w src dst p f) (wide : PairFits w u)
    (len : xs.length = u) (outLen : ys.length = u) (h : Packed src dst p f xs ys m) :
    Runs w (sweep unpack) m (3+(u*9+3)) (passWrites dst u)
      (fun v => Input v src dst p f ∧ WordsAt v dst (encode ys)) := by
  have hd := fit.destHigh
  let I := Decoding src dst p f ys
  have init : I 0 m := by
    refine ⟨h.data, ?_⟩
    intro j hj
    have lt : j < xs.length := by omega
    simp only [Nat.not_lt_zero, ite_false]
    exact ⟨xs[j], by rw [h.slots j lt, slot, dite_eq_left hj]⟩
  have stable : ∀ k {s v}, SameOutside motion s v → I k s → I k v := by
    rintro k s v fr ⟨data, slots⟩
    have loc := fr.mono motion_sub
    refine ⟨data.frame fit (loc.mono (local_sub dst u)), ?_⟩
    intro j hj
    have eq := loc (dst+j) (by rw [mem_local]; omega)
    simp only [eq]
    exact slots j hj
  have step : ∀ k, k < u → ∀ s, s 20 = (k : ℤ) → s 23 = 1 → I k s →
      Runs w unpack s 4 (inner dst u) (I (k+1)) := by
    rintro k hk s idx _ ⟨data, slots⟩
    have lt : k < ys.length := by omega
    have val := slots k lt
    rw [ite_eq_right (lt_irrefl k)] at val
    obtain ⟨a,ha⟩ := val
    apply (unpack_run fit wide data.args hk idx ha).mono (slot_inner hk) le_rfl
    intro v fr hv
    refine ⟨data.frame fit (fr.mono (slot_sub hk)), ?_⟩
    intro j hj
    by_cases eq : j = k
    · subst j
      simpa using hv
    have same := fr (dst+j) (by simp only [Finset.mem_insert, auxRegs, mem_rg]; omega)
    simp only [same, show j < k+1 ↔ j < k by omega]
    exact slots j hj
  apply (sweep_run I fit.room fit.count hd h.data.args.rows init stable step).result
  rintro v _ ⟨data, slots⟩
  refine ⟨data, ids_iff.mp ?_⟩
  intro j hj
  simpa only [ite_eq_left (show j < u by omega)] using slots j hj

/-- Repeated IDs are allowed. The only large writable region is the input ID array.
For u = 0 the three loops take their exits without executing any divisions. -/
theorem inPlace_run (fit : Fits w src dst p f) (wide : PairFits w u)
    (args : Args m src dst u p) (keys : KeysAt m src f) (len : xs.length = u)
    (input : WordsAt m dst (encode xs)) :
    Runs w inPlace m (65*u+21) (writes dst u) (Result src dst p f xs) := by
  have init : Packed src dst p f xs [] m := by
    refine ⟨⟨args, keys⟩, ?_⟩
    intro j hj
    simpa [slot] using (ids_iff.mpr input) j hj
  rw [show 65*u+21 = (56*u+15)+(3+(u*9+3)) by omega]
  apply ((packed_medium fit wide len).run init).seq_same
  rintro v _ ⟨⟨hv, _⟩, split⟩
  have outLen := (scatter_length f p xs).trans len
  exact (decode_run fit wide len outLen hv).mono (Finset.subset_insert _ _) le_rfl
    (fun _ fr result => ⟨result.2, (fr _ (split_out fit.destHigh)).trans split, result.1⟩)

end CVPRelease.Radix
