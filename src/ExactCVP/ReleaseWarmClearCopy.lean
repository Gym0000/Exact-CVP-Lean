import ExactCVP.ReleaseWarmClearSetup

/-! # Flat appends and rectangular transposition with exact placement -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

variable {W : Window} {s u : Memory} {p q m n l b a z : ℕ} {x : Fin l → ℤ}
  {e r : Fin 256} {xs : List ℤ}

theorem offset_one (k : ℕ) : offset 1 1 k = k := by simp [offset, Nat.mod_one]

theorem copy_exact (low : 257 < q) (sep : q+l ≤ p) (hi : p+l ≤ W.hi)
    (ends : s e.val = ((q+l : ℕ) : ℤ)) (len : s r.val = (l : ℤ)) (hr : 40 ≤ r.val)
    (next : s 213 = (p : ℤ)) (data : RowAt s q x) (fit : Edge.Fits (W.env 0).width x) :
    ∃ u, ExactRun W (copy e r) s u (scanTicks l) (scanWrites p (p+l)) ∧
      u 213 = ((p+l : ℕ) : ℤ) ∧ RowAt u p x := by
  refine scan_exact (linear_space (d := 0) low sep hi (Nat.zero_le _)) ?_
    (copy_setup low sep (by omega) ends len hr next)
  exact ⟨fun i => by rw [offset_one, data i, sub_zero],
    fun i => by rw [offset_one, data i]; exact fit i, fit⟩

theorem copy_words (low : 257 < q) (sep : q+l ≤ p) (hi : p+l ≤ W.hi)
    (ends : s e.val = ((q+l : ℕ) : ℤ)) (len : s r.val = (l : ℤ)) (hr : 40 ≤ r.val)
    (next : s 213 = (p : ℤ)) (size : xs.length = l) (data : WordsAt s q xs)
    (fit : OutStream.Widths xs b) (wide : b ≤ W.width) :
    ∃ u, ExactRun W (copy e r) s u (scanTicks l) (scanWrites p (p+l)) ∧
      u 213 = ((p+l : ℕ) : ℤ) ∧ WordsAt u p xs := by
  subst l
  exact copy_exact (x := xs.get) low sep hi ends len hr next data
    (fun i => (fit _ (List.get_mem xs i)).trans (wide.trans (WarmTargets.env_width W)))

theorem transpose_exact {X : Split.IntTable m n} (low : 257 < q)
    (sep : q+m*n ≤ p) (hi : p+n*m ≤ W.hi) (hm : m ≤ W.hi) (hn : n ≤ W.hi)
    (src : s 212 = (q : ℤ)) (rect : s 40 = ((m*n : ℕ) : ℤ))
    (height : s 209 = (m : ℤ)) (cols : s 201 = (n : ℤ)) (next : s 213 = (p : ℤ))
    (data : TableAt s q X) (fit : Edge.FitsTable (W.env 0).width X) :
    ∃ u, ExactRun W transpose s u (scanTicks (n*m)) (scanWrites p (p+n*m)) ∧
      u 213 = ((p+n*m : ℕ) : ℤ) ∧ TableAt u p (fun j i => X i j) := by
  let y := fun i : Fin (n*m) => X i.modNat i.divNat
  have room : MoveSpace W p q (n*m) m n 0 := by
    refine ⟨low, by omega, hi, hm, hn, Nat.zero_le _, fun i => ?_⟩
    exact (Nat.add_lt_add_left (Edge.flat_bound i.modNat i.divNat) q).trans_le sep
  have cell (i : Fin (n*m)) : s (q + offset m n i.val) = y i := by
    rw [offset, ← Nat.add_assoc]
    exact data i.modNat i.divNat
  have source : Source W q m n 0 y s := by
    refine ⟨fun i => by rw [cell, sub_zero], fun i => ?_, fun i => fit i.modNat i.divNat⟩
    rw [cell]
    exact fit i.modNat i.divNat
  obtain ⟨u, path, free, out⟩ := scan_exact room source
    (transpose_setup low sep (by omega) hm hn src rect height cols next)
  exact ⟨u, path, free, Edge.tableAt_iff_flat.mpr out⟩

/-- The whole ABI of a clearing call, excluding the already populated
warm registers. Cells 200–209 survive, including the saved height. -/
def bank := rg 20 4 ∪ rg 30 14 ∪ rg 210 4 ∪ {220,256}

def writes (p z : ℕ) := bank ∪ Finset.Ico p z

theorem mem_bank {i : ℕ} : i ∈ bank ↔
    (20 ≤ i ∧ i < 24) ∨ (30 ≤ i ∧ i < 44) ∨ (210 ≤ i ∧ i < 214) ∨ i = 220 ∨ i = 256 := by
  simp only [bank, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton, or_assoc]

theorem mem_writes {i : ℕ} : i ∈ writes p z ↔ i ∈ bank ∨ (p ≤ i ∧ i < z) := by
  rw [writes, Finset.mem_union, Finset.mem_Ico]

theorem scan_sub {c : ℕ} (left : p ≤ a) (right : c ≤ z) : scanWrites a c ⊆ writes p z := by
  intro i hi
  rw [mem_scan] at hi
  rw [mem_writes, mem_bank]
  omega

theorem writes_sub {c : ℕ} (left : p ≤ a) (right : c ≤ z) : writes a c ⊆ writes p z := by
  intro i hi
  rw [mem_writes, mem_bank] at hi ⊢
  omega

theorem keep_before (fr : SameOutside (writes p z) s u) (i : ℕ) (low : 257 < i)
    (before : i < p) : u i = s i :=
  fr i (by rw [mem_writes, mem_bank]; omega)

theorem keep_after (fr : SameOutside (writes p z) s u) (i : ℕ) (low : 257 < i)
    (after : z ≤ i) : u i = s i :=
  fr i (by rw [mem_writes, mem_bank]; omega)

theorem keep_words (fr : SameOutside (writes p z) s u) (low : 257 < q)
    (sep : q + xs.length ≤ p) (data : WordsAt s q xs) : WordsAt u q xs :=
  fun i => (keep_before fr _ (by omega) (by omega)).trans (data i)

theorem keep_row (fr : SameOutside (writes p z) s u) (low : 257 < q)
    (sep : q+l ≤ p) (data : RowAt s q x) : RowAt u q x :=
  fun i => (keep_before fr _ (by omega) (by omega)).trans (data i)

theorem keep_table {X : Split.IntTable m n} (fr : SameOutside (writes p z) s u)
    (low : 257 < q) (sep : q+m*n ≤ p) (data : TableAt s q X) : TableAt u q X :=
  Edge.tableAt_iff_flat.mpr (keep_row fr low sep (Edge.tableAt_iff_flat.mp data))

theorem scan_keep (fr : SameOutside (scanWrites p z) s u) (low : 257 < p)
    (i : ℕ) (ge : 40 ≤ i) (lt : i < 256) (ne : i ≠ 213) : u i = s i :=
  fr i (by rw [mem_scan]; omega)

#print axioms copy_exact
#print axioms transpose_exact

end CVPRelease.WarmClear
