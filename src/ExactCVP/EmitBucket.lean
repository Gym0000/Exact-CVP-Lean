import ExactCVP.EmitProduct
import ExactCVP.EmitFetch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

/-- Values that remain live across bucket iterations. -/
structure Tables {u : ℕ} (m : Memory) (h j C : ℕ) (f g : Fin u → ℕ) : Prop where
  num : m 204 = (C : ℤ)
  left : m 211 = (h : ℤ)
  right : m 212 = (j : ℤ)
  zero : m 32 = 0
  one : m 33 = 1
  first : m 34 = ((h+C+C : ℕ) : ℤ)
  second : m 35 = ((j+C+C : ℕ) : ℤ)
  sortedL : SortedAt m h C f
  sortedR : SortedAt m j C g

theorem tables_frame {u h j C p n : ℕ} {f g : Fin u → ℕ} {m z : Memory}
    (tables : Tables m h j C f g) (high : 256 < h) (sep : h+C+C+u ≤ j)
    (stopAt : j+C+C+u ≤ p) (fr : SameOutside (area 31 p n) m z) :
    Tables z h j C f g := by
  have hold (i : ℕ) (lo : 31 ≤ i) (hi : i < 256) : z i = m i :=
    area_read fr lo (by omega) (by omega)
  exact ⟨(hold 204 (by decide) (by decide)).trans tables.num,
    (hold 211 (by decide) (by decide)).trans tables.left,
    (hold 212 (by decide) (by decide)).trans tables.right,
    (hold 32 (by decide) (by decide)).trans tables.zero,
    (hold 33 (by decide) (by decide)).trans tables.one,
    (hold 34 (by decide) (by decide)).trans tables.first,
    (hold 35 (by decide) (by decide)).trans tables.second,
    sorted_preserved tables.sortedL (fun _ _ _ => area_read fr (by omega) (by omega) (by omega)),
    sorted_preserved tables.sortedR (fun _ _ _ => area_read fr (by omega) (by omega) (by omega))⟩

def loadCode : Text :=
  .seq (block (fetchOps r[211] r[34] r[25] r[26]))
       (block (fetchOps r[212] r[35] r[27] r[28]))

theorem load_run {w : Window} {m : Memory} {u h j C c p : ℕ} {f g : Fin u → ℕ}
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ p)
    (endAt : p ≤ w.hi) (lt : c < C) (idx : m 30 = (c : ℤ)) (tabs : Tables m h j C f g) :
    Runs w loadCode m 10 (Finset.Ico 25 29)
      (fun z => Loaded 25 26 p (ids f c) z ∧ Loaded 27 28 p (ids g c) z) := by
  have l : Runs w (block (fetchOps r[211] r[34] r[25] r[26])) m 5 {25,26}
      (Loaded 25 26 p (ids f c)) :=
    fetch_run _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      high (by omega) endAt lt tabs.left tabs.first tabs.num idx tabs.sortedL
  have run : Runs w loadCode m (5+5) ({25,26} ∪ {27,28} : Finset ℕ)
      (fun z => Loaded 25 26 p (ids f c) z ∧ Loaded 27 28 p (ids g c) z) := by
    apply l.seq
    intro z fr left
    have r : Runs w (block (fetchOps r[212] r[35] r[27] r[28])) z 5 {27,28}
        (Loaded 27 28 p (ids g c)) :=
      fetch_run _ _ _ _ (by decide) (by decide) (by decide) (by decide)
        (by omega) stopAt endAt lt ((fr 212 (by simp)).trans tabs.right)
        ((fr 35 (by simp)).trans tabs.second) ((fr 204 (by simp)).trans tabs.num)
        ((fr 30 (by simp)).trans idx)
        (sorted_preserved tabs.sortedR (fun i _ _ => fr i (by simp; omega)))
    apply r.result
    intro v keep right
    exact ⟨loaded_preserved left (keep 25 (by simp)) (keep 26 (by simp))
      (fun i _ _ => keep i (by simp; omega)), right⟩
  apply run.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [Finset.mem_Ico]
  omega

/- Register 29 counts remaining buckets. Register 30 is the bucket number. -/
def advanceOps : Ops := [.sub r[29] r[29] r[33], .add r[30] r[30] r[33]]

theorem advance_run {w : Window} {m : Memory} {c n : ℕ}
    (room : 256 < w.hi) (size : n+1 ≤ w.hi) (small : c ≤ w.hi)
    (count : m 29 = ((n+1 : ℕ) : ℤ)) (idx : m 30 = (c : ℤ)) (one : m 33 = 1) :
    Runs w (block advanceOps) m 2 (Finset.Ico 29 31)
      (fun z => z 29 = (n : ℤ) ∧ z 30 = ((c+1 : ℕ) : ℤ)) := by
  have word1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wordN : bits ((n : ℤ)+1) ≤ (w.env 0).width := by simpa using address_word size
  have wordC : addressBits c ≤ (w.env 0).width := address_word small
  apply Runs.block
  · simp [advanceOps, safeBlock, safeOp, Named.Op.lower, Op.eval, Op.instruction,
      memoryAddresses, operands, Finsupp.update_apply, count, idx, one, word1, wordN, wordC]
    omega
  · simp [advanceOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [advanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, count, idx, one]

def openCode : Text := .seq loadCode (block advanceOps)

theorem open_run {w : Window} {m : Memory} {u h j C c p n : ℕ} {f g : Fin u → ℕ}
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ p)
    (endAt : p ≤ w.hi) (rem : c+(n+1) = C)
    (count : m 29 = ((n+1 : ℕ) : ℤ)) (idx : m 30 = (c : ℤ)) (tabs : Tables m h j C f g) :
    Runs w openCode m 12 (Finset.Ico 25 31)
      (fun z => Loaded 25 26 p (ids f c) z ∧ Loaded 27 28 p (ids g c) z ∧
        z 29 = (n : ℤ) ∧ z 30 = ((c+1 : ℕ) : ℤ)) := by
  have look := load_run high sep stopAt endAt (by omega) idx tabs
  have sub : Finset.Ico 25 29 ∪ Finset.Ico 29 31 ⊆ Finset.Ico (25 : ℕ) 31 := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_Ico] at hi ⊢
    omega
  have second : ∀ z, SameOutside (Finset.Ico 25 29) m z →
      Loaded 25 26 p (ids f c) z ∧ Loaded 27 28 p (ids g c) z →
      Runs w (block advanceOps) z 2 (Finset.Ico 29 31)
        (fun v => Loaded 25 26 p (ids f c) v ∧ Loaded 27 28 p (ids g c) v ∧
          v 29 = (n : ℤ) ∧ v 30 = ((c+1 : ℕ) : ℤ)) := by
    rintro z fr ⟨left, right⟩
    apply (advance_run (w := w) (by omega) (by omega) (by omega) ((fr 29 (by simp)).trans count)
      ((fr 30 (by simp)).trans idx) ((fr 33 (by simp)).trans tabs.one)).result
    intro v keep regs
    have same (i : ℕ) (hi : 256 < i) (_ : i < p) := keep i (by rw [Finset.mem_Ico]; omega)
    exact ⟨loaded_preserved left (keep 25 (by simp)) (keep 26 (by simp)) same,
      loaded_preserved right (keep 27 (by simp)) (keep 28 (by simp)) same, regs⟩
  exact (look.seq second).mono sub le_rfl (fun _ _ h => h)

def bucketCode : Text := .seq openCode productCode

/-- Read both histogram entries and offsets, then emit exactly one product. -/
theorem bucket_run {w : Window} {m : Memory} {u h j C c p n : ℕ} {f g : Fin u → ℕ}
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ p)
    (endAt : p+2*((ids f c).product (ids g c)).length ≤ w.hi) (rem : c+(n+1) = C)
    (dst : m 20 = (p : ℤ)) (count : m 29 = ((n+1 : ℕ) : ℤ))
    (idx : m 30 = (c : ℤ)) (tabs : Tables m h j C f g) :
    Runs w bucketCode m (11*(ids f c).length + 10*((ids f c).product (ids g c)).length + 15)
      (area 31 p ((ids f c).product (ids g c)).length)
      (fun z => Written p ((ids f c).product (ids g c)) z ∧
        z 29 = (n : ℤ) ∧ z 30 = ((c+1 : ℕ) : ℤ)) := by
  have setup := open_run high sep stopAt (by omega : p ≤ w.hi) rem count idx tabs
  apply prepare (s := 27) (b := 11*(ids f c).length + 10*((ids f c).product (ids g c)).length + 3)
    setup _ (by decide) (by omega)
  · rintro z fr ⟨⟨nx, a, ha, sa, pa, xs⟩, ⟨ny, b, hb, sb, pb, ys⟩, cn, ci⟩
    have run := product_run ha sa hb sb endAt (by omega) ((fr 20 (by simp)).trans dst)
      nx pa ny pb ((fr 32 (by simp)).trans tabs.zero) ((fr 33 (by simp)).trans tabs.one) xs ys
    exact run.result fun _ keep out => ⟨out,
      (area_read keep (by decide) (by decide) (by omega)).trans cn,
      (area_read keep (by decide) (by decide) (by omega)).trans ci⟩
  · intro i hi
    rw [Finset.mem_Ico] at hi
    rw [area_mem]
    omega

end Emit
end Pilot.B
