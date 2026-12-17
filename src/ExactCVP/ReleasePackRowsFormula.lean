import ExactCVP.ReleasePackRowsDistinct

/-! # Signed integer formula and the size of the write sets -/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {src dst u d ids out w : ℕ} {x : Fin d → ℤ}
  {X : IntTable u d} {m v : Memory}

/-- A direct expression over the original signed integers. The first
coordinate becomes the most significant radix digit. -/
theorem key_eq_foldl (hx : Edge.Fits w x) :
    (key w x : ℤ) =
      (List.ofFn x).foldl (fun a z => a * (2 * 2^w) + (z + 2^w)) 0 := by
  have bias : (scale w : ℤ) = 2^w := by rw [scale_eq]; norm_cast
  have base : (radix w : ℤ) = 2 * 2^w := by rw [radix, Nat.cast_add, bias, two_mul]
  let step (a z : ℤ) := a * (2 * 2^w) + (z + 2^w)
  have pref : ∀ n ≤ d, (accum w x n : ℤ) = ((List.ofFn x).take n).foldl step 0 := by
    intro n hn
    induction n with
    | zero => simp [accum]
    | succ n ih =>
      let i : Fin d := ⟨n, hn⟩
      have len : i.val < (List.ofFn x).length := by simp
      have prev : (accum w x i.val : ℤ) = ((List.ofFn x).take i.val).foldl step 0 :=
        ih (by omega)
      change (accum w x (i.val+1) : ℤ) = ((List.ofFn x).take (i.val+1)).foldl step 0
      rw [accum_step, Nat.cast_add, Nat.cast_mul, (digit_spec (hx i)).1, bias, base, prev,
        List.take_add_one, List.getElem?_eq_getElem len, Option.toList_some, List.foldl_append,
        List.getElem_ofFn]
      rfl
  simpa only [key, List.take_of_length_le (show (List.ofFn x).length ≤ d by simp), step]
    using pref d le_rfl

theorem Packed.horner (h : Packed m src dst w X v) (hx : Edge.FitsTable w X) (i : Fin u) :
    v (dst+i.val) =
      (List.ofFn (X i)).foldl (fun a z => a * (2 * 2^w) + (z + 2^w)) 0 :=
  (h.keysAt i).trans (key_eq_foldl (hx i))

/-- Seven scratch cells, four descriptor writes, the compiler cell and
exactly u output positions. -/
theorem packWrites_card (high : 256 < dst) : (packWrites dst u).card = u + 12 := by
  have split : packWrites dst u = packWrites 0 0 ∪ rg dst u := by
    ext a
    rw [Finset.mem_union, mem_packWrites, mem_packWrites, mem_rg]
    omega
  have sep : Disjoint (packWrites 0 0) (rg dst u) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_packWrites] at ha
    rw [mem_rg] at hb
    omega
  rw [split, Finset.card_union_of_disjoint sep, show (packWrites 0 0).card = 12 by decide]
  simp [rg, Nat.add_comm]

/-- The three arrays remain linear in the number of rows, independently
of the number of bits per key. -/
theorem distinctWrites_card (lay : SortLayout W src dst ids out u d) :
    (distinctWrites dst ids out u).card = 3*u + 16 := by
  let low := distinctWrites 0 0 0 0
  have split : distinctWrites dst ids out u = low ∪ (rg dst u ∪ (rg ids u ∪ rg out u)) := by
    ext a
    simp only [low, Finset.mem_union, mem_distinctWrites, mem_rg]
    omega
  have sep : Disjoint low (rg dst u ∪ (rg ids u ∪ rg out u)) := by
    have keyHigh := lay.pack.destHigh
    have idHigh := lay.idHigh
    have outHigh := lay.output.high
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_distinctWrites] at ha
    simp only [Finset.mem_union, mem_rg] at hb
    omega
  have keysFree : Disjoint (rg dst u) (rg ids u ∪ rg out u) :=
    Finset.disjoint_union_right.mpr ⟨apart_disjoint lay.keyIDs, apart_disjoint lay.output.keys⟩
  rw [split, Finset.card_union_of_disjoint sep, Finset.card_union_of_disjoint keysFree,
    Finset.card_union_of_disjoint (apart_disjoint lay.output.array), show low.card = 16 by decide]
  simp [rg]
  omega

#print axioms key_eq_foldl
#print axioms packWrites_card
#print axioms distinctWrites_card

end CVPRelease.PackRows
