import ExactCVP.ReleaseDigitRAMSteps

/-! # One iteration writes exactly one offset and advances the product -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (bits Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Log ExactRun Observed)
open ScoreRAM (Traced)
open Chunks (blockLog indirect)
open Tiny (window leafCount)
open Backsolve (digits)

variable {W : Window} {out n a k p : ℕ} {m : Memory}

/-- At the seventh body instruction the machine stores the signed word.
There are no indirect reads anywhere in the body. -/
def bodyLog (out a : ℕ) (i : Fin n) : Log :=
  List.replicate 6 none ++ ([some (.write (out+i.val) (digits n a i))] ++ List.replicate 5 none)

theorem store_exact (i : Fin n) (lay : Layout W out n a)
    (ptr : m 23 = ((out + i.val : ℕ) : ℤ)) (val : m 26 = digits n a i) :
    ∃ u, Traced W (block storeOps) m u 1 {out+i.val}
      [some (.write (out+i.val) (digits n a i))] ∧ u (out+i.val) = digits n a i := by
  have hi := (lay.slot i).1
  have room := lay.room
  have eff : (m 23).toNat = out+i.val := by rw [ptr, Int.toNat_natCast]
  have wp : bits (m 23) ≤ (W.env 0).width := ptr.symm ▸ address_word hi.le
  have wv : bits (m 26) ≤ (W.env 0).width := val.symm ▸ (arithmetic a i).signed.trans lay.code
  have safe : safeBlock W storeOps m := by
    simp [storeOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, eff, wp, wv, hi]
    omega
  have frame : writesIn {out+i.val} storeOps m := by
    simp [storeOps, writesIn, Named.Op.lower, writeAddress, eff]
  refine ⟨_, ⟨ExactRun.ofBlock storeOps safe frame, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [storeOps, Named.Op.lower])
    simp [storeOps, blockLog, Named.Op.lower, instruction, indirect, eff, val]
  · simp [storeOps, evalBlock, Named.Op.lower, eval, eff, val]

theorem advance_exact (i : Fin n) (lay : Layout W out n a)
    (hk : k < n) (hp : p < W.hi) (h : Live (k+1) p i.val m)
    (d : m 25 = (leafCount (i.val+1) : ℤ)) :
    ∃ u, Traced W (block advanceOps) m u 5 fixed (List.replicate 5 none) ∧
      Live k (p+1) (i.val+1) u := by
  have room := lay.room
  have b := arithmetic a i
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have three : bits (3 : ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have two : 2 ≤ (W.env 0).width := three
  have wk : bits ((k : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hk.trans_le lay.rank)
  have safe : safeBlock W advanceOps m := by
    simp [advanceOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower,
      instruction, eval, operands, memoryAddresses, Finsupp.update_apply, h.one, h.radius,
      h.multiplier, h.left, h.three, h.ptr, d, one, three, wk, address_word hp.le,
      b.modulus.trans lay.code, b.radius.trans lay.code, (factor_bits i.val).trans two]
    omega
  have frame : writesIn fixed advanceOps m := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress, mem_fixed]
  refine ⟨_, ⟨ExactRun.ofBlock advanceOps safe frame, rfl,
    Observed.ops _ (by simp [advanceOps, Named.Op.lower]) rfl⟩, ?_⟩
  constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.one, h.radius, h.multiplier, h.left, h.three, h.ptr, d, scale, toggle]

/-- A sharper frame for a single iteration keeps every earlier offset intact. -/
theorem body_exact (i : Fin n) (lay : Layout W out n a) (hk : k < n)
    (h : Live (k+1) (out+i.val) i.val m) (ord : m 211 = (a : ℤ)) :
    ∃ u, Traced W body m u 12 (insert (out+i.val) fixed) (bodyLog out a i) ∧
      Live k (out+(i.val+1)) (i.val+1) u ∧ u (out+i.val) = digits n a i := by
  obtain ⟨x, compute, hx, d, z⟩ := compute_exact i lay h ord
  obtain ⟨y, put, stored⟩ := store_exact i lay hx.ptr z
  obtain ⟨hi, free⟩ := lay.slot i
  have keep (r : ℕ) (hr : r ∈ fixed) : y r = x r :=
    put.frame _ (by rw [Finset.mem_singleton]; exact fun e => free (e ▸ hr))
  have hy := hx.keep (u := y) fun r hr _ _ => keep r hr
  obtain ⟨v, step, hv⟩ := advance_exact i lay hk hi hy ((keep 25 (by decide)).trans d)
  have sub : fixed ⊆ insert (out+i.val) fixed := Finset.subset_insert ..
  have hit : ({out+i.val} : Finset ℕ) ⊆ insert (out+i.val) fixed :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  rw [Nat.add_assoc] at hv
  exact ⟨v, (compute.enlarge sub).seq ((put.enlarge hit).seq (step.enlarge sub)),
    hv, (step.frame _ free).trans stored⟩

#print axioms store_exact
#print axioms advance_exact
#print axioms body_exact

end CVPRelease.DigitRAM
