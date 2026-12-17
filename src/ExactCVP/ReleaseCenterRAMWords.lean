import ExactCVP.ReleaseCenterRAMPlaced

/-! # Contiguous rational row and integer list in the library word encoding -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

def rowWords (a : ℚ) (f : Fin n → ℚ) := qw a ++ (List.ofFn fun j => qw (f j)).flatten

theorem rowWords_length (a : ℚ) (f : Fin n → ℚ) : (rowWords a f).length = 2 + 2*n := by
  have len (n : ℕ) (g : Fin n → ℚ) :
      (List.ofFn fun j => qw (g j)).flatten.length = 2*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih (fun j => g j.succ)]
      simp [qw, Nat.mul_succ, Nat.add_comm]
  rw [rowWords, List.length_append, len]
  rfl

private theorem pair_fields (m : Memory) (row : ℕ) (f : Fin n → ℚ) :
    WordsAt m row (List.ofFn fun j => qw (f j)).flatten ↔
      ∀ j : Fin n, m (row + 2*j.val) = (f j).num ∧ m (row + 2*j.val + 1) = ((f j).den : ℤ) := by
  induction n generalizing row with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    change WordsAt m row ((f 0).num :: ((f 0).den : ℤ) ::
      (List.ofFn fun j : Fin n => qw (f j.succ)).flatten) ↔ _
    rw [wordsAt_cons, wordsAt_cons, ih (row+1+1) (fun j => f j.succ)]
    have adj (j : Fin n) : row + 2*j.succ.val = row + 1 + 1 + 2*j.val := by
      rw [Fin.val_succ]
      omega
    constructor
    · rintro ⟨num, den, rest⟩
      refine Fin.cases ?_ (fun j => ?_)
      · simpa using And.intro num den
      · rw [adj]
        exact rest j
    · intro h
      have head := h 0
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at head
      refine ⟨head.1, head.2, fun j => ?_⟩
      simpa only [adj] using h j.succ

theorem row_fields :
    WordsAt m row (rowWords a f) ↔ m row = a.num ∧ m (row+1) = (a.den : ℤ) ∧
      ∀ j : Fin n, m (slot row j.val) = (f j).num ∧
        m (slot row j.val + 1) = ((f j).den : ℤ) := by
  change WordsAt m row (a.num :: (a.den : ℤ) :: (List.ofFn fun j => qw (f j)).flatten) ↔ _
  rw [wordsAt_cons, wordsAt_cons, pair_fields]
  simp only [show ∀ j, row + 1 + 1 + 2*j = slot row j by intro j; unfold slot; omega]

theorem coord_fields : WordsAt m vec (vw x) ↔ ∀ j : Fin n, m (vec+j.val) = x j := by
  constructor
  · intro h j
    have hit := wordsAt_get h j.val (by simpa only [vw, List.length_ofFn] using j.isLt)
    simpa only [vw, List.getElem_ofFn] using hit
  · intro h j
    have hj : j.val < n := by simpa only [vw, List.length_ofFn] using j.isLt
    change m (vec+j.val) = (List.ofFn x)[j.val]'(by rw [List.length_ofFn]; exact hj)
    rw [List.getElem_ofFn]
    exact h ⟨j.val, hj⟩

theorem resident_iff :
    Resident m row vec a f x ↔ m 248 = (n : ℤ) ∧ m 249 = (row : ℤ) ∧ m 250 = (vec : ℤ) ∧
      WordsAt m row (rowWords a f) ∧ WordsAt m vec (vw x) := by
  rw [row_fields, coord_fields]
  constructor
  · intro h
    exact ⟨h.count, h.base, h.coords, ⟨h.num, h.den, fun j => ⟨h.nums j, h.dens j⟩⟩, h.entry⟩
  · rintro ⟨cnt, base, coords, ⟨num, den, fields⟩, entries⟩
    exact ⟨cnt, base, coords, num, den, fun j => (fields j).1, fun j => (fields j).2, entries⟩

theorem Output.words {c : ℚ} {w : ℕ} (out : Output c w u) : WordsAt u 222 (qw c) := by
  rw [qw, wordsAt_cons, wordsAt_cons]
  exact ⟨out.num, out.den, wordsAt_nil _ _⟩

#print axioms rowWords
#print axioms resident_iff

end CVPRelease.CenterRAM

