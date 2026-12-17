import ExactCVP.ReleaseSpineRAMStore

/-! # Memory invariants and the width bound shared by all calls -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {m n a d b j k l L F : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open CacheRAM (Materialized targets diagonals predecessors denominator cells)

/-- The initial two words are stored verbatim. Only the successor pairs
are canonical, even if the first two frames have the same offset. -/
def record (f : Frame n) (p : Fraction) : List ℤ :=
  [f.start, p.num, p.den, f.result.index, f.cut, if f.result.variance.isSome then 0 else 1]

theorem record_length (f : Frame n) (p : Fraction) : (record f p).length = 6 := rfl

def actual (p : Fraction) (i : ℕ) (f : Frame n) : Fraction :=
  if i = 0 then p else pack f.variance

/-- A high-memory segment with exactly the chronological records. -/
def Stored (v : Memory) (d : ℕ) (p : Fraction) (fs : List (Frame n)) : Prop :=
  ∀ i (hi : i < fs.length), WordsAt v (top d i) (record fs[i] (actual p i fs[i]))

theorem top_zero (d : ℕ) : top d 0 = d := rfl

theorem top_succ (d j : ℕ) : top d (j+1) = top d j + 6 := by unfold top; omega

theorem top_add (d j k : ℕ) : top d (j+k) = top (top d j) k := by unfold top; omega

theorem Stored.single (row : WordsAt v d (record f p)) : Stored v d p [f] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact row

theorem Stored.cons (head : WordsAt v d (record f p))
    (tail : Stored v (d+6) (pack g.variance) (g::fs)) : Stored v d p (f::g::fs) := by
  intro i hi
  cases i with
  | zero => exact head
  | succ i =>
    have h := tail i (Nat.lt_of_succ_lt_succ hi)
    rw [List.getElem_cons_succ, top_succ, show top d i + 6 = top (d+6) i by unfold top; omega]
    cases i <;> exact h

theorem cache_keep (mat : Materialized a C u)
    (keep : ∀ r, a ≤ r → r < a+cells n → v r = u r) : Materialized a C v := by
  refine ⟨fun i j => (keep _ ?_ ?_).trans (mat.entries i j),
    fun i => (keep _ ?_ ?_).trans (mat.target i),
    fun i => (keep _ ?_ ?_).trans (mat.diag i),
    fun i => (keep _ ?_ ?_).trans (mat.prev i),
    (keep _ ?_ ?_).trans mat.den, mat.positive⟩
  all_goals try simp only [cells, denominator, predecessors, diagonals, targets]
  all_goals try omega
  have := Nat.mul_le_mul_right n i.isLt.le
  omega

theorem Layout.cursor (lay : Layout a d n) (j : ℕ) : 257 ≤ top d j :=
  lay.dest.trans (Nat.le_add_right ..)

theorem Layout.disjoint (lay : Layout a d n) (hk : j+k ≤ n+1) :
    Disjoint (writes (top d j) k) (rg a (cells n)) := by
  apply Finset.disjoint_left.mpr
  intro r hr addr
  rw [mem_writes, ← top_add] at hr
  rw [mem_rg] at addr
  have sep := lay.separate
  have high := lay.high
  rcases hr with low | hit
  · have := bank_low low; omega
  unfold apart at sep
  unfold top at hit
  omega

/-- Every prefix preserves the budget, cache base, and full cache, including
all off-diagonal entries and target products. -/
theorem Layout.preserved {h : ℕ} (lay : Layout a d n) (hk : j+k ≤ n+1)
    (x : Input a h C p u) (fr : SameOutside (writes (top d j) k) u v) :
    v 205 = (n : ℤ) ∧ v 210 = (a : ℤ) ∧ Materialized a C v := by
  have high := lay.cursor j
  refine ⟨(fr _ ?_).trans x.rank, (fr _ ?_).trans x.base, cache_keep x.resident ?_⟩
  · rw [mem_writes, mem_bank, NextNorm.mem_writes]; omega
  · rw [mem_writes, mem_bank, NextNorm.mem_writes]; omega
  exact fun r lo hi => fr r fun h => Finset.disjoint_left.mp (lay.disjoint hk) h
    (mem_rg.mpr ⟨lo, hi⟩)

theorem Layout.after_save {h : ℕ} (lay : Layout a d n) (hj : j ≤ n)
    (x : Input a h C p u) (fr : SameOutside (saveWrites (top d j)) u v) :
    Input a h C p v := by
  obtain ⟨rank, base, mat⟩ := lay.preserved (Nat.succ_le_succ hj) x (fr.mono (save_sub _))
  have high := lay.cursor j
  refine ⟨rank, base, (fr _ ?_).trans x.offset, (fr _ ?_).trans x.num,
    (fr _ ?_).trans x.den, mat⟩
  all_goals rw [mem_save]; omega

theorem after_control {h : ℕ} (high : 257 ≤ a) (x : Input a h C p u) :
    Input a h C p (u.update ctl 1) :=
  x.frame high ((SameOutside.refl _ u).update
    (by simp [WindowStep.mem_writes, show ctl = 256 from rfl]) 1)

theorem after_save_output (lay : Layout a d n) (hj : j ≤ n)
    (out : NextNorm.Output a f.start C p (f.data sq) f.variance u v)
    (fr : SameOutside (saveWrites (top d j)) v w) :
    NextNorm.Output a f.start C p (f.data sq) f.variance u w := by
  have keep (r : ℕ) (hr : r ≤ 216) : w r = v r := by
    have := lay.cursor j
    exact fr r (by rw [mem_save]; omega)
  have same := keep 55 (by decide)
  have num := keep 56 (by decide)
  have den := keep 57 (by decide)
  refine ⟨lay.after_save hj out.input fr,
    ⟨(keep _ (by decide)).trans out.saved.index, (keep _ (by decide)).trans out.saved.lo,
      (keep _ (by decide)).trans out.saved.hi, (keep _ (by decide)).trans out.saved.gap,
      (keep _ (by decide)).trans out.saved.pow⟩,
    ⟨same.trans out.result.stop, by rw [same]; exact out.result.none, ?_⟩,
    fun e => ⟨num.trans (out.skipped e).1, den.trans (out.skipped e).2⟩, ?_,
    fun ht => (keep _ (by decide)).trans (out.gcd ht), ?_, ?_⟩
  · intro ht; rw [num, den]; exact out.result.some ht
  · intro ht
    exact ⟨num.trans (out.pair ht).num, den.trans (out.pair ht).den⟩
  · rw [keep 53 (by decide)]; exact out.least
  · rw [keep 53 (by decide)]; exact out.first

/-- Width and value are needed even in the rank-zero case where the
conditional call is bypassed. -/
structure Admissible (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (b : ℕ)
    (f : Frame n) (p : Fraction) : Prop where
  member : f ∈ plan sq s n
  value : (p.num : ℚ) / p.den = f.variance
  width : inputBits C p ≤ entryBits C b
  paid : 0 < n → FrameCall sq s C b f p

structure Family (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (b : ℕ) : Prop where
  pos : 0 < s
  nonneg : ∀ i, 0 ≤ sq i
  lengths : ∀ i, Spine.Fits b (sq i)
  seed : Spine.Fits b s
  calls : ∀ f ∈ plan sq s n, Admissible sq s C b f (pack f.variance)

theorem family (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < s) (val : (p.num : ℚ) / p.den = s) :
    let C := cache D X y
    let sq := gsLengthSq A
    let b := 3 * inputBits C p
    Family sq s C b ∧ Admissible sq s C b (Spine.call sq 0 s n) p := by
  intro C sq b
  have len := NextNorm.seed_lengths rep full p
  have seed := NextNorm.seed_variance C pos val
  have nonneg := CVPBase.gsLengthSq_nonneg A
  have head : Spine.call sq 0 s n ∈ plan sq s n := by
    obtain ⟨_, eq⟩ := List.head?_eq_some_iff.mp (Spine.head_plan sq s n)
    rw [eq]; exact List.mem_cons_self
  refine ⟨⟨pos, nonneg, len, seed, fun f hf => ?_⟩,
    ⟨head, val, ?_, fun hn => (NextNorm.plan_interface rep full hn pos val).2.2.2.2.1⟩⟩
  · have width := (Spine.plan_bits (le_refl n) nonneg pos len seed f hf).2.1
    exact ⟨hf, NextNorm.fraction_value _, NextNorm.input_bound C width,
      fun hn => (NextNorm.plan_interface rep full hn pos val).2.2.2.2.2 f hf⟩
  · unfold b
    rw [NextNorm.entryBits_seed]
    omega

/-- The five physical input ports and the three live driver registers. -/
structure Ready (a d j : ℕ) (C : Cache n) (f : Frame n) (p : Fraction) (u : Memory) : Prop where
  input : Input a f.start C p u
  cursor : u 217 = (top d j : ℤ)
  count : u 218 = (j : ℤ)
  more : u 219 = 1

#print axioms record
#print axioms actual
#print axioms family
#print axioms after_save_output

end CVPRelease.SpineRAM
