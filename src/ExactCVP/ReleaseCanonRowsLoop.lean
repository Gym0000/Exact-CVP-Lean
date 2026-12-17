import ExactCVP.ReleaseCanonRowsCode

/-! # Exact descending word transfer on the charged machine -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {xs : List ℤ}

structure Copying (p d : ℕ) (xs : List ℤ) (k : ℕ) (s : Memory) : Prop where
  one : s 254 = 1
  count : s 200 = (k : ℤ)
  src : s 201 = (p : ℤ)
  dst : s 202 = (d : ℤ)
  input : WordsAt s p xs
  copied : ∀ i : Fin xs.length, k ≤ i.val → s (d+i.val) = xs.get i

theorem Copying.control (h : Copying p d xs k s) (high : 257 < p) (sep : p+xs.length ≤ d) :
    Copying p d xs k (s.update ctl 1) := by
  have fr : SameOutside {256} s (s.update ctl 1) :=
    (SameOutside.refl _ s).update (by decide) 1
  exact ⟨(fr 254 (by decide)).trans h.one, (fr 200 (by decide)).trans h.count,
    (fr 201 (by decide)).trans h.src, (fr 202 (by decide)).trans h.dst,
    fun i => (fr _ (by rw [Finset.mem_singleton]; omega)).trans (h.input i),
    fun i hi => (fr _ (by rw [Finset.mem_singleton]; omega)).trans (h.copied i hi)⟩

theorem Copying.step (h : Copying p d xs (k+1) s)
    (high : 257 < p) (sep : p+xs.length ≤ d) (top : d+xs.length ≤ W.hi)
    (hk : k < xs.length) (wide : bits (xs.get ⟨k,hk⟩) ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block copyOps) s u 5 (loopWrites d xs.length) ∧ Copying p d xs k u := by
  have word : bits (s (p+k)) ≤ (W.env 0).width := by
    rw [show s (p+k) = xs.get ⟨k,hk⟩ from h.input ⟨k,hk⟩]
    exact wide
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wk : addressBits k ≤ (W.env 0).width := address_word (i := k) (by omega)
  have wc : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wo : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ap : bits ((p : ℤ)+k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have ad : bits ((d : ℤ)+k) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have ep : ((p : ℤ)+k).toNat = p+k := by omega
  have ed : ((d : ℤ)+k).toNat = d+k := by omega
  have n20 : p+k ≠ 20 := by omega
  have n200 : p+k ≠ 200 := by omega
  have away : 200 ≠ d+k := by omega
  have safe : safeBlock W copyOps s := by
    simp [copyOps, safeBlock, safeOp, lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, h.one, h.count, h.src, h.dst, wp, wd, wk, wc, wo, ap, ad,
      ep, ed, n20, n200, word]
    omega
  let E : Finset ℕ := {20,22,200,d+k}
  have mem (i : ℕ) : i ∈ E ↔ i = 20 ∨ i = 22 ∨ i = 200 ∨ i = d+k := by
    simp only [E, Finset.mem_insert, Finset.mem_singleton]
  have sub : E ⊆ loopWrites d xs.length := by
    intro i hi
    rw [mem] at hi
    simp only [loopWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  have wr : writesIn E copyOps s := by
    simp [copyOps, writesIn, lower, writeAddress, eval, Finsupp.update_apply, h.count,
      h.one, h.dst, ed, mem]
  have path := ExactRun.ofBlock copyOps safe wr
  have data : evalBlock copyOps s (d+k) = s (p+k) := by
    simp [copyOps, evalBlock, lower, eval, Finsupp.update_apply, h.one, h.count, h.src,
      h.dst, ep, ed, n20, n200]
  refine ⟨_, path.enlarge sub, (path.frame _ (by rw [mem]; omega)).trans h.one, ?_,
    (path.frame _ (by rw [mem]; omega)).trans h.src,
    (path.frame _ (by rw [mem]; omega)).trans h.dst,
    fun i => (path.frame _ (by rw [mem]; omega)).trans (h.input i), ?_⟩
  · simp [copyOps, evalBlock, lower, eval, Finsupp.update_apply, h.one, h.count, h.dst, ed, away]
  · intro i hi
    rcases hi.eq_or_lt with he | lt
    · subst k
      exact data.trans (h.input i)
    · exact (path.frame _ (by rw [mem]; omega)).trans (h.copied i lt)

/-- The destination may contain arbitrary words before the transfer. -/
theorem copy_loop (high : 257 < p) (sep : p+xs.length ≤ d) (top : d+xs.length ≤ W.hi)
    (one : s 254 = 1) (count : s 200 = (xs.length : ℤ))
    (src : s 201 = (p : ℤ)) (dst : s 202 = (d : ℤ))
    (input : WordsAt s p xs) (wide : ∀ a ∈ xs, bits a ≤ (W.env 0).width) :
    ∃ u, ExactRun W loopText s u (loopTicks xs.length) (loopWrites d xs.length) ∧
      WordsAt u d xs := by
  have start : Copying p d xs xs.length s :=
    ⟨one, count, src, dst, input, fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi)⟩
  have ctrl : ctl ∈ loopWrites d xs.length := Finset.mem_union_left _ (by decide)
  obtain ⟨u, path, done, _⟩ := ExactRun.countdown (r := 200) (b := block copyOps)
    (I := Copying p d xs) (ticks := 5) (show 256 < W.hi by omega) ctrl
    (show xs.length ≤ W.hi by omega) (fun _ _ h => h.count) (fun _ _ h => h.control high sep)
    (fun j _ hj h => h.step high sep top hj (wide _ (List.get_mem _ _))) start
  exact ⟨u, path, fun i => done.copied i (Nat.zero_le _)⟩

#print axioms Copying.step
#print axioms copy_loop

end CVPRelease.CanonRows
