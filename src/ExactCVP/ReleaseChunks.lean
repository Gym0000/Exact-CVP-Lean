import ExactCVP.Base
import CVP.BlockIndex
import ExactCVP.ReleaseChunksAccess
import ExactCVP.ReleaseChunksTriple

/-! # Streaming padded search blocks

* `copyText` uses runtime inputs in 200–204. `copy_run` is the composable
  contract. `copy_placed` and `copy_accesses` expose the physical execution.
* `countText` reads 202 and 203, returning the number of blocks in 205.
  `count_exact` specifies the entire final memory.
* `triple_run` fills three tables in a single memory. `executed_minimum`
  transports an original minimum to scores read from those machine results.

The fixed texts do not contain any of the logical tables or indices.
The block size may exceed every source length.
-/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N T src dst : ℕ} {w : Window}

/-- Positive natural payloads in the input file's one-word representation.
Their values need not identify positions uniquely. -/
theorem copy_keys_run {m : Memory} {f : Fin N → ℕ}
    (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (keys : Pilot.B.KeysAt m src f) (positive : ∀ i, 0 < f i)
    (wide : ∀ j, addressBits (f (address hN b j)) ≤ (w.env 0).width) :
    Runs w copyText m (copyTicks T) (copyWrites dst T) (fun u =>
      Pilot.B.KeysAt u dst (chunk hN f b) ∧ (∀ j : Fin T, 0 < u (dst + j.val)) ∧
      Pilot.B.KeysAt u src f ∧ Args u src dst N T b.val ∧ u 205 = m 205) := by
  have table : TableAt m src (fun i => (f i : ℤ)) := keys
  apply (copy_run hN hT b lay args table wide).result
  intro u fr out
  exact ⟨out.data, out.positive (fun i => Int.natCast_pos.mpr (positive i)), out.source,
    out.args, fr 205 (lay.args_outside (by decide) (by decide))⟩

/-- Every word written during the count fits even the original length width.
The divisor is read directly, so it need only fit the caller's width. -/
theorem count_widths (hN : 0 < N) (hT : 0 < T) :
    bits (1 : ℤ) ≤ addressBits N ∧ bits ((N : ℤ) - 1) ≤ addressBits N ∧
      bits (((N : ℤ) - 1) / (T : ℤ)) ≤ addressBits N ∧
      bits (blocks N T : ℤ) ≤ addressBits N := by
  rw [show (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) by omega, ← Int.natCast_ediv]
  exact ⟨Nat.size_le_size (show 1 ≤ N from hN), Nat.size_le_size (Nat.sub_le _ _),
    Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)), count_bits hN hT⟩

/-- Any actual load reads a selected address, never a preceding block or
a padded cell past the end. This follows from the ordered physical trace. -/
theorem copy_read_bounds {m : Memory} {f : Fin N → ℤ} {P : Program} {s v : State}
    (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val)
    (table : TableAt m src f) (wide : FitsChunk w hN b f)
    (hm : s.mem = m) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered copyText) s.pc))
    {tick d p : ℕ} (time : tick < copyTicks T) (support : v ∈ (run P tick s).support)
    (fetch : P[v.pc]? = some (.load d p)) :
    let a := (v.mem p).toNat
    src + b.val * T ≤ a ∧ a < src + b.val * T + T ∧ a < src + N ∧ a < w.hi ∧
      ∃ i : Fin T, a = src + (address hN b i).val ∧ v.mem a = chunk hN f b i := by
  have trace := copy_accesses hN hT b lay args table wide hm live placed
  have ht : tick < (copyLog src dst hN b f).length := by rw [copyLog_length]; exact time
  have event := trace tick ht v support
  have mem : indirect v.mem P[v.pc]? ∈ copyLog src dst hN b f :=
    event.symm ▸ List.getElem_mem ht
  rw [fetch] at mem
  simp [indirect, copyLog, roundLog] at mem
  obtain ⟨i, loc, val⟩ := mem
  refine ⟨?_, ?_, ?_, ?_, i, loc, val⟩
  all_goals
    have first := start_lt hN hT b
    have last := lay.srcEnd
    change (v.mem p).toNat = src + min (b.val * T + i.val) (N - 1) at loc
    omega

/-- Exact cardinality of the copy's write allowance, including control. -/
theorem copyWrites_card (lay : Layout w src dst N T) :
    (copyWrites dst T).card = T + 7 := by
  have sep : Disjoint (rg 20 6 ∪ ({256} : Finset ℕ)) (rg dst T) := by
    apply Finset.disjoint_left.mpr
    intro a ha hd
    obtain ⟨l, r⟩ := mem_rg.mp hd
    have free := lay.dstFree (a - dst) (by omega)
    rw [Nat.add_sub_of_le l] at free
    exact free (Finset.mem_union_left _ ha)
  rw [copyWrites, Finset.card_union_of_disjoint sep]
  have size : (rg dst T).card = T := by simp [rg]
  rw [size, show (rg 20 6 ∪ ({256} : Finset ℕ)).card = 7 by decide, Nat.add_comm]

/-- Summing the per-block costs over the whole table has just one
rounding allowance, even for a single entirely partial block. -/
theorem all_blocks_ticks (hN : 0 < N) (hT : 0 < T) :
    blocks N T * copyTicks T ≤ 18 * N + 11 * (T - 1) := by
  have upper : blocks N T * T ≤ N + T - 1 := Nat.div_mul_le_self _ _
  have count := (block_count_bounds hN hT).2
  rw [(copyTicks_rate T).1, Nat.mul_add, Nat.mul_left_comm (blocks N T) 11 T]
  omega

variable {a b c : Table T}

/-- The caller can have different live state and different placement for
every triple. Only the three descriptions and the code fragment are fixed. -/
structure Calls (w : Window) (a b c : Table T) (P : Program)
    (start : a.Index → b.Index → c.Index → State) : Prop where
  space : TripleSpace w a b c
  widthA : ∀ x, bits (a.word x) ≤ (w.env 0).width
  widthB : ∀ x, bits (b.word x) ≤ (w.env 0).width
  widthC : ∀ x, bits (c.word x) ≤ (w.env 0).width
  input : ∀ i j k, TripleInput a b c i j k (start i j k).mem
  live : ∀ i j k, (start i j k).halted = false
  placed : ∀ i j k, At P (start i j k).pc (fragment ctl (lowered tripleText) (start i j k).pc)

variable {P : Program} {start : a.Index → b.Index → c.Index → State}

/-- Scores read directly from supported states after the fixed triple call.
This set makes no assumption about the final memory or the search answer. -/
def executedScores (a b c : Table T) (P : Program)
    (start : a.Index → b.Index → c.Index → State) (score : ℤ → ℤ → ℤ → ℝ) : Set ℝ :=
  {s | ∃ i j k, ∃ v ∈ (run P (tripleTicks T) (start i j k)).support,
    ∃ x y z : Fin T, score (v.mem (a.dst + x.val)) (v.mem (b.dst + y.val))
      (v.mem (c.dst + z.val)) = s}

/-- The semantic run has a single result with the three exact tables. -/
theorem Calls.result (calls : Calls w a b c P start) (hT : 0 < T)
    (i : a.Index) (j : b.Index) (k : c.Index) :
    ∃ v, run P (tripleTicks T) (start i j k) = PMF.pure v ∧
      TripleOutput a b c i j k v.mem := by
  obtain ⟨_, path, out⟩ := triple_exact hT calls.space (calls.input i j k)
    (fun x => calls.widthA (address a.pos i x))
    (fun y => calls.widthB (address b.pos j y))
    (fun z => calls.widthC (address c.pos k z))
  obtain ⟨v, mem, _, _, spans⟩ := path.steps (start i j k) rfl
  exact ⟨v, (spans P (calls.live i j k) (calls.placed i j k) _ le_rfl).run, mem.symm ▸ out⟩

/-- The set of physically observable scores is exactly the upstream set
of padded scores. The comparison is pointwise in all three indices. -/
theorem executedScores_eq (calls : Calls w a b c P start) (hT : 0 < T)
    (score : ℤ → ℤ → ℤ → ℝ) :
    executedScores a b c P start score = paddedScores a.pos b.pos c.pos T
      (fun x y z => score (a.word x) (b.word y) (c.word z)) := by
  ext s
  constructor
  · rintro ⟨i, j, k, v, hv, x, y, z, rfl⟩
    obtain ⟨u, path, out⟩ := calls.result hT i j k
    rw [path] at hv
    obtain rfl : v = u := (PMF.mem_support_pure_iff _ _).mp hv
    refine ⟨i, j, k, x, y, z, ?_⟩
    rw [out.x x, out.y y, out.z z]
    rfl
  · rintro ⟨i, j, k, x, y, z, rfl⟩
    obtain ⟨v, path, out⟩ := calls.result hT i j k
    refine ⟨i, j, k, v, ?_, x, y, z, ?_⟩
    · rw [path]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    · rw [out.x x, out.y y, out.z z]
      rfl

/-- An original minimum is attained by the physical copies, and no combination
of real or repeated padding words can improve on it. -/
theorem executed_minimum (calls : Calls w a b c P start) (hT : 0 < T)
    (score : ℤ → ℤ → ℤ → ℝ) (x : Fin a.n) (y : Fin b.n) (z : Fin c.n)
    (least : ∀ i j k, score (a.word x) (b.word y) (c.word z) ≤
      score (a.word i) (b.word j) (c.word k)) :
    IsLeast (executedScores a b c P start score) (score (a.word x) (b.word y) (c.word z)) := by
  rw [executedScores_eq calls hT]
  exact transport_minimum a.pos b.pos c.pos hT
    (fun i j k => score (a.word i) (b.word j) (c.word k)) x y z least

end CVPRelease.Chunks
