import ExactCVP.ReleaseRadixOrder

/-! Optional repeated use of the in-place scatter, controlled by register 206. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst b j k : ℕ} {f : Fin u → ℕ} {m : Memory}
variable {xs : List (Fin u)}

def advance : Ops :=
  [.add r[203] r[203] r[203], .const r[20] 1, .sub r[206] r[206] r[20]]

/-- The same fixed program handles any runtime bit count. -/
def sortIDs : Text := .whilePos r[206] (.seq inPlace (block advance))

def sortWrites (dst u : ℕ) := insert 203 (insert 206 (writes dst u))

theorem sortIDs_clean : coinFree (lowered sortIDs) = true := rfl

theorem counter_width (hk : k ≤ b) (hw : b ≤ (w.env 0).width) :
    bits (k : ℤ) ≤ (w.env 0).width :=
  Nat.size_le.mpr (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (hk.trans hw)))

theorem advance_run (fit : Fits w src dst (2^j) f) (args : Args m src dst u (2^j))
    (count : m 206 = ((k+1 : ℕ) : ℤ)) (hw : k+1 ≤ (w.env 0).width) :
    Runs w (block advance) m 3 ({203,206,20} : Finset ℕ)
      (fun v => v 203 = ((2^(j+1) : ℕ) : ℤ) ∧ v 206 = (k : ℤ)) := by
  have room := fit.room
  have wp : bits ((2:ℤ)^j) ≤ (w.env 0).width := by
    simpa using (show bits ((2^j : ℕ) : ℤ) ≤ (w.env 0).width from fit.divisor)
  have wk : bits ((k : ℤ)+1) ≤ (w.env 0).width := by
    simpa using counter_width (w := w) le_rfl hw
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [advance, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, count, args.place, wp, wk, w1]
    omega
  · simp [advance, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [advance, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      count, args.place, pow_succ, mul_two]

def Stage (src dst : ℕ) (f : Fin u → ℕ) (xs : List (Fin u)) (j k : ℕ) (s : Memory) :=
  Input s src dst (2^j) f ∧ s 206 = (k : ℤ) ∧ WordsAt s dst (encode (passes f xs j))

theorem stage_ctrl (lay : Layout w src dst u b b) (h : Stage src dst f xs j k m) :
    Stage src dst f xs j k (m.update ctl 1) := by
  have hd := lay.destHigh
  have hs := lay.sourceHigh
  obtain ⟨⟨⟨srcReg,dstReg,rows,place⟩,keys⟩,count,ids⟩ := h
  have eq (a : ℕ) (ha : a ≠ 256) : m.update ctl 1 a = m a := by
    simp [Finsupp.update_apply, show ctl = 256 from rfl, ha]
  refine ⟨⟨⟨(eq _ (by decide)).trans srcReg, (eq _ (by decide)).trans dstReg,
    (eq _ (by decide)).trans rows, (eq _ (by decide)).trans place⟩,
    fun i => (eq _ (by omega)).trans (keys i)⟩, (eq _ (by decide)).trans count,
    fun i => (eq _ (by omega)).trans (ids i)⟩

theorem sort_round (lay : Layout w src dst u b b) (bound : ∀ i, f i < 2^b)
    (wide : PairFits w u) (len : xs.length = u) (balance : j+(k+1) = b)
    (h : Stage src dst f xs j (k+1) m) :
    Runs w (.seq inPlace (block advance)) m (65*u+21+3) (sortWrites dst u)
      (Stage src dst f xs (j+1) k) := by
  have hs := lay.sourceHigh
  have hd := lay.destHigh
  have hw := lay.keyWidth
  have fit : Fits w src dst (2^j) f :=
    (show Layout w src dst u b j from
      { lay with placeWidth := by omega }).fits bound
  have sub : writes dst u ⊆ sortWrites dst u :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have length := (passes_perm f xs j).length_eq.trans len
  have run := inPlace_run fit wide h.1.args h.1.keys length h.2.2
  refine (run.mono sub le_rfl (next := fun s => Result src dst (2^j) f (passes f xs j) s ∧
    s 206 = ((k+1 : ℕ) : ℤ)) ?_).seq_same ?_
  · intro v fr hv
    exact ⟨hv, (fr _ (by rw [mem_writes]; omega)).trans h.2.1⟩
  · rintro v _ ⟨hv, count⟩
    refine (advance_run fit hv.saved.args count (by omega)).mono ?_ le_rfl ?_
    · simp [Finset.insert_subset_iff, sortWrites, mem_writes]
    · rintro z fr ⟨place, count'⟩
      have eq (a : ℕ) (ha : 256 < a) : z a = v a :=
        fr _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      exact ⟨⟨⟨(fr _ (by simp)).trans hv.saved.args.source,
        (fr _ (by simp)).trans hv.saved.args.dest, (fr _ (by simp)).trans hv.saved.args.rows,
        place⟩, fun i => (eq _ (by omega)).trans (hv.saved.keys i)⟩, count',
        fun i => (eq _ (by omega)).trans (hv.output i)⟩

/-- The full sort returns ordinary ID words and exact stable groups for every key.
The final place is 2^b, and the remaining count is zero. -/
structure SortedIDs (src dst b : ℕ) (f : Fin u → ℕ) (xs : List (Fin u)) (s : Memory) : Prop where
  saved : Input s src dst (2^b) f
  done : s 206 = 0
  output : WordsAt s dst (encode (passes f xs b))
  perm : (passes f xs b).Perm xs
  ordered : (passes f xs b).Pairwise (fun a b => f a ≤ f b)
  stable : ∀ c, (passes f xs b).filter (fun i => f i == c) = xs.filter (fun i => f i == c)

theorem sortIDs_run (lay : Layout w src dst u b b) (bound : ∀ i, f i < 2^b)
    (wide : PairFits w u) (args : Args m src dst u 1) (keys : KeysAt m src f)
    (len : xs.length = u) (ids : WordsAt m dst (encode xs)) (count : m 206 = (b : ℤ)) :
    Runs w sortIDs m (b*(65*u+27)+3) (sortWrites dst u) (SortedIDs src dst b f xs) := by
  let I (k : ℕ) (s : Memory) := k ≤ b ∧ Stage src dst f xs (b-k) k s
  have init : I b m := by
    refine ⟨le_rfl, ?_⟩
    rw [Nat.sub_self]
    exact ⟨⟨args, keys⟩, count, ids⟩
  have ctrl : ctl ∈ sortWrites dst u := by
    simp [sortWrites, mem_writes, show ctl = 256 from rfl]
  apply Runs.whilePos (r := r[206]) (I := I) (ticks := 65*u+21+3)
    (lay.fits bound).room ctrl init
  · rintro k s ⟨hk, stage⟩
    change (0 < s 206 ↔ k ≠ 0) ∧ bits (s 206) ≤ _
    rw [stage.2.1]
    exact ⟨by omega, counter_width hk lay.keyWidth⟩
  · rintro k s ⟨hk, stage⟩
    apply (sort_round lay bound wide len (by omega : b-(k+1)+(k+1) = b) stage).result
    intro v _ hv
    rw [show b-(k+1)+1 = b-k by omega] at hv
    exact ⟨by omega, stage_ctrl lay hv⟩
  · rintro v ⟨_, hv⟩
    have last := stage_ctrl lay hv
    exact ⟨last.1, last.2.1, last.2.2, passes_perm _ _ _, passes_sorted bound xs,
      passes_stable _ _ _⟩

end CVPRelease.Radix
