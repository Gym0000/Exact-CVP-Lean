import ExactCVP.ReleaseTransportSetup

/-!
# Constructing the scratch address on the machine

First copy the public descriptors and form the vector end in register 204.
Register 20 then undergoes ten in-place squarings. The last addition sets
the public scratch base without touching any of the space it designates.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Memory addressBits bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Coeff)

variable {n L w dst : ℕ} {y : Coeff n} {m : Memory} {W : Window}

theorem power_word (wide : powerBits L ≤ W.width) {i : ℕ} (hi : i ≤ 10) :
    addressBits (power L i) ≤ (W.env 0).width :=
  data_word (z := (power L i : ℤ)) ((power_bits L hi).trans wide)

/-- The old contents of all destinations except the live pointer in 204
are immaterial. Six direct instructions also suffice for the empty vector. -/
theorem prepare_exact (room : 256 < W.hi) (endV : dst+n ≤ W.hi)
    (wide : powerBits L ≤ W.width) (h : Copied L dst y m) :
    ∃ u, ExactRun W (block prepareOps) m u 6 suffixWrites ∧ u 200 = 1 ∧
      u 202 = (dst : ℤ) ∧ u 203 = (n : ℤ) ∧ u 204 = ((dst+n : ℕ) : ℤ) ∧
      u 20 = (power L 0 : ℤ) := by
  have rank : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have base : addressBits dst ≤ (W.env 0).width := address_word (by omega)
  have len : addressBits L ≤ (W.env 0).width := by
    apply data_word (z := (L : ℤ))
    change L.size ≤ _
    rw [powerBits_eq] at wide
    omega
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have bias : bits (256 : ℤ) ≤ (W.env 0).width := address_word (i := 256) room.le
  have safe : safeBlock W prepareOps m := by
    simp [prepareOps, safeBlock, safeOp, Named.Op.lower, instrOf, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, h.rank, h.wire, h.dest, rank, base, len, bias]
    omega
  have wr : writesIn suffixWrites prepareOps m := by
    simp [prepareOps, writesIn, Named.Op.lower, writtenAt, suffixWrites]
  refine ⟨_, ExactRun.ofBlock prepareOps safe wr, ?_⟩
  simp [prepareOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
    h.rank, h.wire, h.dest, power_zero]

/-- With `i` squarings already complete, each further instruction reads
exactly the current power twice, then overwrites only its own register. -/
theorem squares_spec (room : 256 < W.hi) (wide : powerBits L ≤ W.width)
    (i k : ℕ) (bound : i+k ≤ 10) (start : m 20 = (power L i : ℤ)) :
    safeBlock W (List.replicate k square) m ∧
    writesIn {20} (List.replicate k square) m ∧
    evalBlock (List.replicate k square) m 20 = (power L (i+k) : ℤ) := by
  induction k generalizing i m with
  | zero => exact ⟨trivial, trivial, start⟩
  | succ k ih =>
    have fit := power_word wide (i := i) (by omega)
    have safe : safeOp W m (square.lower bank 0) := by
      simp [safeOp, square, Named.Op.lower, instrOf, operands, memoryAddresses, start, fit]
      omega
    have next : (square.lower bank 0).eval m false 20 = (power L (i+1) : ℤ) := by
      simp [square, Named.Op.lower, evalOp, start, power_succ]
    obtain ⟨tail, wr, result⟩ := ih (i+1) (by omega) next
    rw [List.replicate_succ, safeBlock, writesIn, evalBlock]
    rw [show i+1+k = i+(k+1) by omega] at result
    exact ⟨⟨by simp [square, Named.Op.lower], safe, tail⟩,
      ⟨by simp [square, Named.Op.lower, writtenAt], wr⟩, result⟩

theorem squares_exact (room : 256 < W.hi) (wide : powerBits L ≤ W.width)
    (start : m 20 = (power L 0 : ℤ)) :
    ∃ u, ExactRun W (block (List.replicate 10 square)) m u 10 {20} ∧
      u 20 = (power L 10 : ℤ) := by
  obtain ⟨safe, wr, result⟩ := squares_spec room wide 0 10 le_rfl start
  have path := ExactRun.ofBlock _ safe wr
  rw [List.length_replicate] at path
  exact ⟨_, path, result⟩

theorem finish_exact {e x : ℕ} (room : 256 < W.hi) (endV : e ≤ W.hi)
    (wa : addressBits x ≤ (W.env 0).width) (ptr : m 204 = (e : ℤ))
    (acc : m 20 = (x : ℤ)) :
    ∃ u, ExactRun W (block finishOps) m u 1 {204} ∧ u 204 = ((e+x : ℕ) : ℤ) := by
  have wp : addressBits e ≤ (W.env 0).width := address_word endV
  have safe : safeBlock W finishOps m := by
    simp [finishOps, safeBlock, safeOp, Named.Op.lower, instrOf, operands,
      memoryAddresses, ptr, acc, wp, wa]
    omega
  have wr : writesIn {204} finishOps m := by
    simp [finishOps, writesIn, Named.Op.lower, writtenAt]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [finishOps, evalBlock, Named.Op.lower, evalOp, ptr, acc]

/-- The whole postlude, with its own small footprint. -/
theorem suffix_exact (high : 258 ≤ dst) (h : Copied L dst y m) (w : ℕ) :
    ∃ u, ExactRun (window L w dst n) suffixText m u 17 suffixWrites ∧ Output L dst y u ∧
      Edge.Observed suffixText m (List.replicate 17 none) := by
  let W := window L w dst n
  have room : 256 < W.hi := by change 256 < dst+n; omega
  have wide : powerBits L ≤ W.width := Nat.le_add_left ..
  obtain ⟨a, pre, flag, vec, count, ptr, acc⟩ :=
    prepare_exact room (dst := dst) (n := n) le_rfl wide h
  obtain ⟨b, powers, value⟩ := squares_exact room wide acc
  have saved := (powers.frame 204 (by decide)).trans ptr
  obtain ⟨c, last, final⟩ :=
    finish_exact room (e := dst+n) le_rfl (power_word wide (i := 10) le_rfl) saved value
  have tail := (powers.enlarge (show {20} ⊆ ({20,204} : Finset ℕ) by decide)).seq
    (last.enlarge (by decide))
  have path := pre.seq (tail.enlarge (by decide))
  have firstObs : Edge.Observed (block prepareOps) m (List.replicate 6 none) :=
    Edge.Observed.ops _ (by simp [prepareOps, Named.Op.lower]) rfl
  have sqObs : Edge.Observed (block (List.replicate 10 square)) a (List.replicate 10 none) :=
    Edge.Observed.ops _ (by simp [square, Named.Op.lower]) rfl
  have endObs : Edge.Observed (block finishOps) b [none] :=
    Edge.Observed.ops _ (by simp [finishOps, Named.Op.lower]) rfl
  have obs := firstObs.seq pre rfl (sqObs.seq powers rfl endObs)
  refine ⟨c, path, ⟨(tail.frame 200 (by decide)).trans flag,
    (tail.frame 202 (by decide)).trans vec, (tail.frame 203 (by decide)).trans count,
    final, fun i => (path.frame _ ?_).trans (h.image i)⟩, obs⟩
  simp only [suffixWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

#print axioms prepare_exact
#print axioms squares_spec
#print axioms squares_exact
#print axioms finish_exact
#print axioms suffix_exact

end CVPRelease.Transport
