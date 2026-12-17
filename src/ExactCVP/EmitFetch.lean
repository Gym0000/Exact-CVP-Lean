import ExactCVP.EmitRow
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

theorem sorted_preserved {u h C : ℕ} {m z : Memory} {f : Fin u → ℕ}
    (sorted : SortedAt m h C f) (eq : ∀ i, h ≤ i → i < h+C+C+u → z i = m i) :
    SortedAt z h C f := by
  constructor
  · intro c hc
    exact (eq _ (by omega) (by omega)).trans (sorted.1 c hc)
  · intro c hc
    obtain ⟨o, span, offset, cells⟩ := sorted.2 c hc
    exact ⟨o, span, (eq _ (by omega) (by omega)).trans offset,
      fun i => (eq _ (by omega) (by omega)).trans (cells i)⟩

/-- `base` points to the histogram, `data` to the first array entry.
The intervening array holds offsets relative to `data`. -/
def fetchOps (base data count cursor : Fin 256) : Ops :=
  [.add cursor base r[30], .load count cursor, .add cursor cursor r[204],
   .load cursor cursor, .add cursor data cursor]

def Loaded {u : ℕ} (count cursor p : ℕ) (xs : List (Fin u)) (m : Memory) : Prop :=
  m count = (xs.length : ℤ) ∧ ∃ a : ℕ, 256 < a ∧ a+xs.length ≤ p ∧
    m cursor = (a : ℤ) ∧ Cells m a xs

theorem loaded_preserved {u count cursor p : ℕ} {xs : List (Fin u)} {m z : Memory}
    (loaded : Loaded count cursor p xs m) (hc : z count = m count) (ha : z cursor = m cursor)
    (eq : ∀ i, 256 < i → i < p → z i = m i) : Loaded count cursor p xs z := by
  obtain ⟨num, a, high, span, ptr, cells⟩ := loaded
  exact ⟨hc.trans num, a, high, span, ha.trans ptr,
    cells_preserved cells (fun i _ _ => eq i (by omega) (by omega))⟩

theorem fetch_run {w : Window} {m : Memory} {u h C c p : ℕ} {f : Fin u → ℕ}
    (base data count cursor : Fin 256)
    (lo : count.val < 30) (lo' : cursor.val < 30) (hi : 30 ≤ data.val)
    (diff : count.val ≠ cursor.val)
    (high : 256 < h) (span : h+C+C+u ≤ p) (endAt : p ≤ w.hi) (lt : c < C)
    (ptr : m base.val = (h : ℤ)) (array : m data.val = ((h+C+C : ℕ) : ℤ))
    (num : m 204 = (C : ℤ)) (idx : m 30 = (c : ℤ)) (sorted : SortedAt m h C f) :
    Runs w (block (fetchOps base data count cursor)) m 5 {count.val,cursor.val}
      (Loaded count.val cursor.val p (ids f c)) := by
  obtain ⟨o, bound, offset, cells⟩ := sorted.2 c lt
  have hist := sorted.1 c lt
  have off : m (h+c+C) = (o : ℤ) := by rw [show h+c+C = h+C+c by omega]; exact offset
  have addr1 : ((h : ℤ)+c).toNat = h+c := by omega
  have addr2 : ((h : ℤ)+c+C).toNat = h+c+C := by omega
  have wordH : addressBits h ≤ (w.env 0).width := address_word (i := h) (by omega)
  have wordC : addressBits C ≤ (w.env 0).width := address_word (i := C) (by omega)
  have wordI : addressBits c ≤ (w.env 0).width := address_word (i := c) (by omega)
  have wordO : addressBits o ≤ (w.env 0).width := address_word (i := o) (by omega)
  have wordN : addressBits (ids f c).length ≤ (w.env 0).width :=
    address_word (i := (ids f c).length) (by omega)
  have word1 : bits ((h : ℤ)+c) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := h+c) (by omega)
  have word2 : bits ((h : ℤ)+c+C) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := h+c+C) (by omega)
  have word3 : bits ((h : ℤ)+C+C) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := h+C+C) (by omega)
  have ne1 : h+c ≠ cursor.val := by omega
  have ne2 : h+c+C ≠ cursor.val := by omega
  have ne3 : h+c+C ≠ count.val := by omega
  have ne4 : 204 ≠ count.val := by omega
  have ne5 : 204 ≠ cursor.val := by omega
  have ne6 : data.val ≠ count.val := by omega
  have ne7 : data.val ≠ cursor.val := by omega
  have path : Runs w (block (fetchOps base data count cursor)) m 5 {count.val,cursor.val}
      (fun z => z count.val = ((ids f c).length : ℤ) ∧
        z cursor.val = ((h+C+C+o : ℕ) : ℤ)) := by
    apply Runs.block
    · simp [fetchOps, safeBlock, safeOp, Named.Op.lower, Op.eval, Op.instruction,
        memoryAddresses, operands, Finsupp.update_apply, ptr, array, idx, num, addr1, addr2,
        hist, off, ne1, ne2, ne3, ne4, ne5, ne6, ne7, Ne.symm diff,
        wordH, wordC, wordI, wordO, wordN, word1, word2, word3]
      omega
    · simp [fetchOps, writesIn, Named.Op.lower, Op.writeAddress]
    · simp [fetchOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, array,
        idx, num, addr1, addr2, hist, off, ne1, ne2, ne3, ne4, ne5, ne6, ne7, diff, Ne.symm diff]
  apply path.result
  rintro z fr ⟨size, pos⟩
  refine ⟨size, h+C+C+o, by omega, by omega, pos, ?_⟩
  apply cells_preserved (show Cells m (h+C+C+o) (ids f c) from cells)
  intro i _ _
  exact fr _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

end Emit
end Pilot.B
