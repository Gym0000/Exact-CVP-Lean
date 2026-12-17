import ExactCVP.ReleaseBucketJointCost

/-!
# A sharper frame for the unchanged counting sorts

These are specializations of the pilot's SortLoop, SortZero, SortCount,
SortEnds, SortPlace, SortScatter, Sort and Stable proofs. The pilot uses
`temps` even for a three-operation block. Here the countdown invariant
threads the smaller frame all the way through both indirect scatter writes.
All code and arithmetic invariants come from the original pilot.
-/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory addressBits bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot Pilot.B Pilot.R
open Pilot.B.HashRAM (work in_work ctrl_work)


/-- Only the hash needs the top six registers of this set. -/
def scratch := work 46

theorem mem_scratch {a : ℕ} : a ∈ scratch ↔ (20 ≤ a ∧ a < 46) ∨ a = 256 := in_work
theorem control : ctl ∈ scratch := ctrl_work _

namespace Narrow

theorem sortInit_run {w : Window} {m : Memory} {r : Fin 256} {n : ℕ}
    (room : 256 < w.hi) (reg : 200 ≤ r.val) (hi : n ≤ w.hi) (input : m r.val = (n : ℤ)) :
    Runs w (sortInit r) m 3 scratch (fun z => SortRegs z n 0) := by
  have n20 : r.val ≠ 20 := by omega
  have n21 : r.val ≠ 21 := by omega
  have wn : addressBits n ≤ (w.env 0).width := address_word hi
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  unfold sortInit
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, n20, n21, input, wn, w1, w0]
    omega
  · simp [mem_scratch, writesIn, Named.Op.lower, writeAddress]
  · simp [SortRegs, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, n20, n21, input]

/-- The heap invariant is indexed by the remaining count. Keep a frame from
    the entry memory so each body can read the input pointers and source. -/
theorem sortLoop_run {w : Window} {m : Memory} {r : Fin 256} {n t : ℕ}
    {ops : Ops} {E : Finset ℕ}
    (room : 256 < w.hi) (reg : 200 ≤ r.val) (hi : n ≤ w.hi) (input : m r.val = (n : ℤ))
    (sub : scratch ⊆ E) (acc : ℕ → ℕ) (zero : acc n = 0)
    (I : ℕ → Memory → Prop) (init : I n m)
    (keep : ∀ j {s z}, SameOutside scratch s z → I j s → I j z)
    (step : ∀ j s, j < n → SameOutside E m s → SortRegs s (j+1) (acc (j+1)) →
      I (j+1) s → Runs w (block ops) s t E (fun z => SortRegs z j (acc j) ∧ I j z)) :
    Runs w (sortLoop r ops) m (3 + (n*(t+3)+3)) E (I 0) := by
  let J (j : ℕ) (s : Memory) := SameOutside E m s ∧ SortRegs s j (acc j) ∧ I j s
  have start : Runs w (sortInit r) m 3 E (J n) :=
    (sortInit_run room reg hi input).mono sub le_rfl
      (fun _ fr regs => ⟨fr.mono sub, by rw [zero]; exact regs, keep n fr init⟩)
  apply start.seq_same
  intro s _ hs
  have stable : ∀ j v, J j v → J j (v.update ctl 1) := by
    rintro j v ⟨fr, regs, inv⟩
    have touch := (SameOutside.refl scratch v).update control (1 : ℤ)
    refine ⟨fr.update (sub control) 1, ?_, keep j touch inv⟩
    simpa [SortRegs, Finsupp.update_apply, show ctl = 256 from rfl] using regs
  have round : ∀ j v, j < n → J (j+1) v → Runs w (block ops) v t E (J j) := by
    rintro j v hj ⟨fr, regs, inv⟩
    exact (step j v hj fr regs inv).result (fun _ fr' h => ⟨fr.trans fr', h⟩)
  exact (Runs.countdown (r := r[22]) (I := J) room (sub control) hi hs
    (fun _ _ h => h.2.1.1) stable round).result (fun _ _ h => h.2.2)

theorem sortKeepReg {p n a : ℕ} {m z : Memory} (fr : SameOutside (scratch ∪ rg p n) m z)
    (high : 256 < p) (lo : 200 ≤ a) (hi : a < 256) : z a = m a := by
  apply fr
  simp only [Finset.mem_union, mem_scratch, mem_rg]
  omega

theorem sortKeepKeys {u src p n : ℕ} {f : Fin u → ℕ} {m z : Memory}
    (fr : SameOutside (scratch ∪ rg p n) m z) (high : 257 < src) (sep : src+u ≤ p)
    (keys : KeysAt m src f) : KeysAt z src f := by
  intro i
  refine (fr _ ?_).trans (keys i)
  simp only [Finset.mem_union, mem_scratch, mem_rg]
  omega

theorem sortHeap {m z : Memory} {a : ℕ} (fr : SameOutside scratch m z)
    (hi : 256 < a) : z a = m a := fr a (by simp only [mem_scratch]; omega)

theorem sortSingle {a p n : ℕ} (lo : p ≤ a) (hi : a < p+n) :
    scratch ∪ {a} ⊆ scratch ∪ rg p n :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr
    (mem_rg.mpr ⟨lo, hi⟩))

theorem sortOther {m z : Memory} {a b : ℕ} (fr : SameOutside (scratch ∪ {a}) m z)
    (hi : 256 < b) (ne : b ≠ a) : z b = m b := by
  apply fr
  simp only [Finset.mem_union, mem_scratch, Finset.mem_singleton]
  omega

theorem sortZero_step {w : Window} {m : Memory} {dst j : ℕ}
    (high : 257 < dst) (top : dst+j < w.hi)
    (ptr : m 221 = (dst : ℤ)) (regs : SortRegs m (j+1) 0) :
    Runs w (block sortZeroOps) m 3 (scratch ∪ {dst+j})
      (fun z => SortRegs z j 0 ∧ z (dst+j) = 0) := by
  obtain ⟨cnt, unit, zero⟩ := regs
  have addr : ((dst : ℤ) + j).toNat = dst+j := by omega
  have ne (a : ℕ) (ha : a ≤ 256) : a ≠ dst+j := by omega
  apply Runs.block
  · simp [sortZeroOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, zero, ptr, addr]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortZeroOps, mem_scratch, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, cnt, unit, ptr, addr]
  · simp [SortRegs, sortZeroOps, evalBlock, Named.Op.lower, eval,
      Finsupp.update_apply, cnt, unit, zero, ptr, addr, ne]

/-- Clear each histogram cell without reading its original value. -/
theorem sortZero_run {w : Window} {m : Memory} {dst C : ℕ}
    (size : m 204 = (C : ℤ)) (ptr : m 221 = (dst : ℤ))
    (high : 257 < dst) (top : dst+C ≤ w.hi) :
    Runs w sortZeroCode m (3 + (C*6+3)) (scratch ∪ rg dst C)
      (fun z => SortZeros z dst C) := by
  let I (j : ℕ) (z : Memory) := ∀ c, j ≤ c → c < C → z (dst+c) = 0
  have keep : ∀ j {s z}, SameOutside scratch s z → I j s → I j z := by
    intro j s z fr h c hj hc
    exact (sortHeap fr (by omega)).trans (h c hj hc)
  have run := sortLoop_run (w := w) (r := r[204]) (ops := sortZeroOps) (t := 3)
    (E := scratch ∪ rg dst C) (by omega) (by decide) (by omega) size
    Finset.subset_union_left (fun _ => 0) rfl I
    (fun c h hc => False.elim (by omega)) keep (by
      intro j s hj fr regs ih
      have p := (sortKeepReg (a := 221) fr (by omega) (by decide) (by decide)).trans ptr
      apply (sortZero_step (w := w) high (by omega) p regs).mono
        (sortSingle (by omega) (by omega)) le_rfl
      rintro z frame ⟨reg, done⟩
      refine ⟨reg, ?_⟩
      intro c hjc hc
      by_cases eq : c = j
      · subst c
        exact done
      · exact (sortOther frame (by omega) (by omega)).trans (ih c (by omega) hc))
  exact run.result (fun _ _ h c hc => h c (Nat.zero_le _) hc)

/-- One forward count. The only non-temporary write increments the cell
    selected by the key read from the source. -/
theorem sortCount_step {w : Window} {m : Memory} {src dst u i j c old : ℕ}
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+c < w.hi)
    (index : i+(j+1) = u) (bound : old < u)
    (size : m 202 = (u : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (key : m (src+i) = (c : ℤ)) (cell : m (dst+c) = (old : ℤ))
    (regs : SortRegs m (j+1) 0) :
    Runs w (block sortCountOps) m 8 (scratch ∪ {dst+c})
      (fun z => SortRegs z j 0 ∧ z (dst+c) = ((old+1 : ℕ) : ℤ)) := by
  obtain ⟨cnt, unit, zero⟩ := regs
  have idx : (u : ℤ) - (j+1 : ℤ) = (i : ℤ) := by omega
  have pa : ((src : ℤ) + i).toNat = src+i := by omega
  have pb : ((dst : ℤ) + c).toNat = dst+c := by omega
  have na (a : ℕ) (ha : a ≤ 256) : src+i ≠ a := by omega
  have nb (a : ℕ) (ha : a ≤ 256) : dst+c ≠ a := by omega
  have nr (a : ℕ) (ha : a ≤ 256) : a ≠ dst+c := by omega
  apply Runs.block
  · simp [sortCountOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, size, sp, dp, idx,
      pa, pb, na, nb, key, cell]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortCountOps, mem_scratch, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, cnt, size, sp, dp, idx, pa, pb, na, key]
  · simp [SortRegs, sortCountOps, evalBlock, Named.Op.lower, eval,
      Finsupp.update_apply, cnt, unit, zero, size, sp, dp, idx, pa, pb, na, nb, nr, key, cell]

/-- Count a table of arbitrary precomputed natural keys in a cleared row. -/
theorem sortCount_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (zeros : SortZeros m dst C)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C ≤ w.hi) :
    Runs w sortCountCode m (3 + (u*11+3)) (scratch ∪ rg dst C)
      (fun z => Hist z dst C f) := by
  let I (j : ℕ) (z : Memory) := ∀ c < C, z (dst+c) = (sortSeen f (u-j) c : ℤ)
  have init : I u m := by
    intro c hc
    simp [zeros c hc, sortSeen_zero]
  have keep : ∀ j {s z}, SameOutside scratch s z → I j s → I j z := by
    intro j s z fr h c hc
    exact (sortHeap fr (by omega)).trans (h c hc)
  have run := sortLoop_run (w := w) (r := r[202]) (ops := sortCountOps) (t := 8)
    (E := scratch ∪ rg dst C) (by omega) (by decide) (by omega) size
    Finset.subset_union_left (fun _ => 0) rfl I init keep (by
      intro j s hj fr regs ih
      let i : Fin u := ⟨u-(j+1), by omega⟩
      have idx : i.val+(j+1) = u := by dsimp [i]; omega
      have succ : u-j = i.val+1 := by omega
      have hc := range i
      have size' := (sortKeepReg (a := 202) fr (by omega) (by decide) (by decide)).trans size
      have sp' := (sortKeepReg (a := 220) fr (by omega) (by decide) (by decide)).trans sp
      have dp' := (sortKeepReg (a := 221) fr (by omega) (by decide) (by decide)).trans dp
      have key := sortKeepKeys fr high sep keys i
      have old := (sortSeen_le f i.val (f i)).trans_lt i.isLt
      have tick := sortCount_step (w := w) high sep (by omega) idx old size' sp' dp'
        key (ih (f i) hc) regs
      apply tick.mono (sortSingle (by omega) (by omega)) le_rfl
      rintro z frame ⟨reg, done⟩
      refine ⟨reg, ?_⟩
      intro c cl
      rw [succ, sortSeen_succ f i]
      by_cases eq : f i = c
      · subst c
        simpa using done
      · rw [ite_eq_right eq, Nat.add_zero]
        exact (sortOther frame (by omega) (by omega)).trans (ih c cl))
  apply run.result
  intro z _ h c hc
  simpa only [Nat.sub_zero, sortSeen_all] using h c hc

/-- No entry invariant is imposed on the destination. -/
theorem sortHist_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C ≤ w.hi) :
    Runs w sortHistCode m (3 + (C*6+3) + (3 + (u*11+3))) (scratch ∪ rg dst C)
      (fun z => Hist z dst C f) := by
  apply (sortZero_run buckets dp (by omega) top).seq_same
  intro s fr zeros
  exact sortCount_run range
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans size)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
    (sortKeepKeys fr high sep keys) zeros high sep top

theorem sortKeepHist {u dst C n : ℕ} {f : Fin u → ℕ} {m z : Memory}
    (fr : SameOutside (scratch ∪ rg (dst+C) n) m z) (high : 257 < dst)
    (hist : Hist m dst C f) : Hist z dst C f := by
  intro c hc
  refine (fr _ ?_).trans (hist c hc)
  simp only [Finset.mem_union, mem_scratch, mem_rg]
  omega

theorem sortEnds_step {w : Window} {m : Memory} {dst C i j acc n : ℕ}
    (high : 257 < dst) (top : dst+C+C ≤ w.hi)
    (index : i+(j+1) = C) (bound : acc+n ≤ w.hi)
    (buckets : m 204 = (C : ℤ)) (ptr : m 221 = (dst : ℤ))
    (cell : m (dst+i) = (n : ℤ)) (regs : SortRegs m (j+1) acc) :
    Runs w (block sortEndsOps) m 7 (scratch ∪ {dst+C+i})
      (fun z => SortRegs z j (acc+n) ∧ z (dst+C+i) = ((acc+n : ℕ) : ℤ)) := by
  obtain ⟨cnt, unit, sum⟩ := regs
  have idx : (C : ℤ) - (j+1 : ℤ) = (i : ℤ) := by omega
  have pa : ((dst : ℤ) + i).toNat = dst+i := by omega
  have pb : ((dst : ℤ) + i + C).toNat = dst+C+i := by omega
  have na (a : ℕ) (ha : a ≤ 256) : dst+i ≠ a := by omega
  have nr (a : ℕ) (ha : a ≤ 256) : a ≠ dst+C+i := by omega
  apply Runs.block
  · simp [sortEndsOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, sum, buckets, ptr,
      idx, pa, pb, na, cell]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortEndsOps, mem_scratch, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, cnt, buckets, ptr, idx, pb]
  · simp [SortRegs, sortEndsOps, evalBlock, Named.Op.lower, eval,
      Finsupp.update_apply, cnt, unit, sum, buckets, ptr, idx, pa, pb, na, nr, cell]

/-- Running sums read the histogram and write only the cursor row. -/
theorem sortEnds_run {w : Window} {m : Memory} {dst u C : ℕ} {f : Fin u → ℕ}
    (buckets : m 204 = (C : ℤ)) (ptr : m 221 = (dst : ℤ))
    (hist : Hist m dst C f)
    (high : 257 < dst) (top : dst+C+C ≤ w.hi) (cap : u ≤ w.hi) :
    Runs w sortEndsCode m (3 + (C*10+3)) (scratch ∪ rg (dst+C) C)
      (fun z => Hist z dst C f ∧ SortEnds z dst C f) := by
  let I (j : ℕ) (z : Memory) := ∀ c < C-j, z (dst+C+c) = (sortStart f (c+1) : ℤ)
  have keep : ∀ j {s z}, SameOutside scratch s z → I j s → I j z := by
    intro j s z fr h c hc
    exact (sortHeap fr (by omega)).trans (h c hc)
  have run := sortLoop_run (w := w) (r := r[204]) (ops := sortEndsOps) (t := 7)
    (E := scratch ∪ rg (dst+C) C) (by omega) (by decide) (by omega) buckets
    Finset.subset_union_left (fun j => sortStart f (C-j)) (by simp [sortStart_zero])
    I (fun c hc => False.elim (by omega)) keep (by
      intro j s hj fr regs ih
      let i := C-(j+1)
      have idx : i+(j+1) = C := by dsimp [i]; omega
      have succ : C-j = i+1 := by omega
      have bound := (sortStart_le f (i+1)).trans cap
      rw [sortStart_succ] at bound
      have buckets' := (sortKeepReg (a := 204) fr (by omega) (by decide) (by decide)).trans buckets
      have ptr' := (sortKeepReg (a := 221) fr (by omega) (by decide) (by decide)).trans ptr
      have cell := sortKeepHist fr high hist i (by omega)
      have tick := sortEnds_step high top idx bound buckets' ptr' cell regs
      apply tick.mono (sortSingle (by omega) (by omega)) le_rfl
      rintro z frame ⟨reg, done⟩
      refine ⟨by rw [succ, sortStart_succ]; exact reg, ?_⟩
      intro c hc
      by_cases eq : c = i
      · subst c
        rw [sortStart_succ]
        exact done
      · exact (sortOther frame (by omega) (by omega)).trans (ih c (by omega)))
  apply run.result
  intro z fr h
  exact ⟨sortKeepHist fr high hist, fun c hc => h c (by omega)⟩

/-- A scatter round writes exactly one cursor and one index slot outside
    scratch. Its reads are bounded even when the output slots are arbitrary. -/
theorem sortScatter_step {w : Window} {m : Memory} {src dst C j c pos : ℕ}
    (high : 257 < src) (sep : src+j < dst) (hc : c < C)
    (top : dst+C+C+pos < w.hi)
    (buckets : m 204 = (C : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (key : m (src+j) = (c : ℤ))
    (cursor : m (dst+C+c) = ((pos+1 : ℕ) : ℤ)) (regs : SortRegs m (j+1) 0) :
    Runs w (block sortScatterOps) m 11 (scratch ∪ {dst+C+c, dst+C+C+pos})
      (fun z => SortRegs z j 0 ∧ z (dst+C+c) = (pos : ℤ) ∧ z (dst+C+C+pos) = (j : ℤ)) := by
  obtain ⟨cnt, unit, zero⟩ := regs
  have pa : ((src : ℤ) + j).toNat = src+j := by omega
  have pb : ((dst : ℤ) + C + c).toNat = dst+C+c := by omega
  have pc : ((dst : ℤ) + C + C + pos).toNat = dst+C+C+pos := by omega
  have na (a : ℕ) (ha : a ≤ 256) : src+j ≠ a := by omega
  have nb (a : ℕ) (ha : a ≤ 256) : dst+C+c ≠ a := by omega
  have nr (a : ℕ) (ha : a ≤ 256) : a ≠ dst+C+c := by omega
  have ns (a : ℕ) (ha : a ≤ 256) : a ≠ dst+C+C+pos := by omega
  have diff : dst+C+c ≠ dst+C+C+pos := by omega
  apply Runs.block
  · simp [sortScatterOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, buckets, sp, dp,
      pa, pb, pc, na, nb, nr, key, cursor]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortScatterOps, mem_scratch, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, cnt, unit, buckets, sp, dp, pa, pb, pc, na, nb, nr, key, cursor]
  · simp [SortRegs, sortScatterOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      cnt, unit, zero, buckets, sp, dp, pa, pb, pc, na, nb, nr, ns, diff, key, cursor]

theorem sortTwoCells {a b p n : ℕ} (al : p ≤ a) (ah : a < p+n)
    (bl : p ≤ b) (bh : b < p+n) :
    scratch ∪ {a, b} ⊆ scratch ∪ rg p n := by
  apply Finset.union_subset_union (Finset.Subset.refl _)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_rg]
  exact ⟨⟨al, ah⟩, bl, bh⟩

theorem sortUntouched {m z : Memory} {a b d : ℕ} (fr : SameOutside (scratch ∪ {a, b}) m z)
    (hi : 256 < d) (na : d ≠ a) (nb : d ≠ b) : z d = m d := by
  apply fr
  simp only [Finset.mem_union, mem_scratch, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem sortPending_keep {u dst C j : ℕ} {m z : Memory} {f : Fin u → ℕ}
    (high : 257 < dst) (fr : SameOutside scratch m z) (h : SortPending m dst C f j) :
    SortPending z dst C f j := by
  constructor
  · intro c hc
    exact (sortHeap fr (by omega)).trans (h.1 c hc)
  · intro i hi
    exact (sortHeap fr (by omega)).trans (h.2 i hi)

theorem sortPending_step {w : Window} {u dst C src : ℕ} {m : Memory} {f : Fin u → ℕ}
    (i : Fin u) (hc : f i < C)
    (buckets : m 204 = (C : ℤ)) (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (key : m (src+i.val) = (f i : ℤ))
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C+C+u ≤ w.hi)
    (regs : SortRegs m (i.val+1) 0) (pending : SortPending m dst C f (i.val+1)) :
    Runs w (block sortScatterOps) m 11 (scratch ∪ rg (dst+C) (C+u))
      (fun z => SortRegs z i.val 0 ∧ SortPending z dst C f i.val) := by
  have pos := sortPos_lt f i
  have cursor : m (dst+C+f i) = ((sortPos f i+1 : ℕ) : ℤ) := by
    rw [pending.1 _ hc, sortSeen_succ f i, ite_eq_left rfl, ← Nat.add_assoc]
    rfl
  have tick := sortScatter_step (w := w) high (by omega) hc (by omega)
    buckets sp dp key cursor regs
  apply tick.mono (sortTwoCells (by omega) (by omega) (by omega) (by omega)) le_rfl
  rintro z fr ⟨regs', moved, put⟩
  refine ⟨regs', ?_, ?_⟩
  · intro c h
    by_cases eq : f i = c
    · subst c
      exact moved
    · have old := pending.1 c h
      rw [sortSeen_succ f i, ite_eq_right eq, Nat.add_zero] at old
      exact (sortUntouched fr (by omega) (by omega) (by omega)).trans old
  · intro k hk
    by_cases eq : k = i
    · subst k
      exact put
    · have ne : sortPos f k ≠ sortPos f i := fun he => eq (sortPos_injective f he)
      have diff : k.val ≠ i.val := fun he => eq (Fin.ext he)
      exact (sortUntouched fr (by omega) (by omega) (by omega)).trans
        (pending.2 k (by omega))

/-- The scatter loop itself requires the endpoints and the keys. It does
    not read the histogram or the old index array. -/
theorem sortScatter_pass {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (ends : SortEnds m dst C f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C+C+u ≤ w.hi) :
    Runs w sortScatterCode m (3 + (u*14+3)) (scratch ∪ rg (dst+C) (C+u))
      (fun z => SortPending z dst C f 0) := by
  apply sortLoop_run (r := r[202]) (ops := sortScatterOps) (t := 11)
    (by omega) (by decide) (by omega) size Finset.subset_union_left
    (fun _ => 0) rfl (fun j s => SortPending s dst C f j) (sortPending_init ends)
    (fun _ _ _ => sortPending_keep (by omega))
  intro j s hj fr regs h
  let i : Fin u := ⟨j, hj⟩
  exact sortPending_step i (range i)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans buckets)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
    (sortKeepKeys fr high (by omega) keys i) high sep top regs h

theorem sortScatter_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (hist : Hist m dst C f) (ends : SortEnds m dst C f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+C+C+u ≤ w.hi) :
    Runs w sortScatterCode m (3 + (u*14+3)) (scratch ∪ rg (dst+C) (C+u))
      (fun z => SortedAt z dst C f) :=
  (sortScatter_pass range size buckets sp dp keys ends high sep top).result
    (fun _ fr h => sortPending_done (sortKeepHist fr (by omega) hist) h)

/-- Finish an existing histogram, retaining its cells and all input registers. -/
theorem sortFinish_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f) (hist : Hist m dst C f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2*C+u ≤ w.hi) :
    Runs w (.seq sortEndsCode sortScatterCode) m (3 + (C*10+3) + (3 + (u*14+3)))
      (scratch ∪ rg (dst+C) (C+u)) (fun z => SortedAt z dst C f) := by
  have ends := sortEnds_run (w := w) buckets dp hist (by omega) (by omega) (by omega)
  have sub : scratch ∪ rg (dst+C) C ⊆ scratch ∪ rg (dst+C) (C+u) :=
    Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (Nat.le_add_right ..))
  apply (ends.mono sub le_rfl (fun _ _ h => h)).seq_same
  rintro s fr ⟨hist', ends'⟩
  exact sortScatter_run range
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans size)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans buckets)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
    ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
    (sortKeepKeys fr high (by omega) keys) hist' ends' high sep (by omega)

/-- The separate costs of scanning buckets and positions also work for
    empty inputs and for more buckets than positions. -/
theorem sort_run_cost {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2*C+u ≤ w.hi) :
    Runs w sortCode m (16*C + 25*u + 24) (scratch ∪ rg dst (C+C+u))
      (fun z => SortedAt z dst C f) := by
  have count := sortHist_run (w := w) range size buckets sp dp keys high sep (by omega)
  have rest := count.seq (t₂ := .seq sortEndsCode sortScatterCode)
    (j := 3 + (C*10+3) + (3 + (u*14+3))) (F := scratch ∪ rg (dst+C) (C+u))
    (next := fun z => SortedAt z dst C f) (by
      intro s fr hist
      exact sortFinish_run range
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans size)
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans buckets)
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans sp)
        ((sortKeepReg fr (by omega) (by decide) (by decide)).trans dp)
        (sortKeepKeys fr high sep keys) hist high sep top)
  apply rest.mono _ (by omega) (fun _ _ h => h)
  intro a ha
  simp only [Finset.mem_union, mem_rg, mem_scratch] at ha ⊢
  omega

/-- Linear bound for a single bounded matching trial. Positivity is not
    needed by the more general two-parameter cost theorem above. -/
theorem sort_run {w : Window} {m : Memory} {src dst u C : ℕ} {f : Fin u → ℕ}
    (_ : 0 < u) (_ : 0 < C) (le : C ≤ u) (range : ∀ i, f i < C)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = (C : ℤ))
    (sp : m 220 = (src : ℤ)) (dp : m 221 = (dst : ℤ))
    (keys : KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2*C+u ≤ w.hi) :
    Runs w sortCode m (41*(u+1)) (scratch ∪ rg dst (C+C+u))
      (fun z => SortedAt z dst C f) :=
  (sort_run_cost range size buckets sp dp keys high sep top).mono
    (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

def byKeyWrites (u C dst : ℕ) := scratch ∪ rg 220 2 ∪ rg dst (C+C+u)

theorem setBuckets_run {w : Window} {m : Memory} {s d : Fin 256} {src dst : ℕ}
    (hs : s.val = 209 ∨ s.val = 210) (hd : d.val = 211 ∨ d.val = 212)
    (sp : m s.val = (src:ℤ)) (dp : m d.val = (dst:ℤ))
    (high : 257 < src) (sep : src ≤ dst) (top : dst ≤ w.hi) :
    Runs w (setBuckets s d) m 3 (scratch ∪ rg 220 2)
      (fun z => z 220 = (src:ℤ) ∧ z 221 = (dst:ℤ)) := by
  have sw : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have dw : addressBits dst ≤ (w.env 0).width := address_word top
  have ns : s.val ≠ 20 := by omega
  have nd : d.val ≠ 20 := by omega
  have nd' : d.val ≠ 220 := by omega
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, ns, nd, nd', sp, dp, sw,dw,show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [mem_scratch, writesIn,Named.Op.lower, writeAddress]
  · simp [evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ns, nd, nd', sp, dp]

theorem byKey_run {w : Window} {m : Memory} {src dst u k : ℕ} {f : Fin u → ℕ}
    {s d : Fin 256} (good : Good u k) (range : ∀ i, f i < 2^k)
    (hs : s.val = 209 ∨ s.val = 210) (hd : d.val = 211 ∨ d.val = 212)
    (size : m 202 = (u : ℤ)) (buckets : m 204 = ((2^k:ℕ) : ℤ))
    (sp : m s.val = (src : ℤ)) (dp : m d.val = (dst : ℤ))
    (keys : B.KeysAt m src f)
    (high : 257 < src) (sep : src+u ≤ dst) (top : dst+2^k+2^k+u ≤ w.hi) :
    Runs w (byKey s d) m (3+41*(u+1)) (byKeyWrites u (2^k) dst)
      (fun z => B.SortedAt z dst (2^k) f) := by
  have pow0 : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  have st := setBuckets_run (w := w) hs hd sp dp high (by omega) (by omega)
  have mid := st.seq (t₂ := B.sortCode) (j := 41*(u+1)) (F := scratch ∪ rg dst (2^k+2^k+u))
      (next := fun z => B.SortedAt z dst (2^k) f) (by
    rintro v frame ⟨a,b⟩
    refine sort_run good.pos (by positivity) good.buckets range
      ((frame 202 (by simp [mem_scratch])).trans size) ((frame 204 (by simp [mem_scratch])).trans buckets)
      a b ?_ high sep (by omega)
    intro i
    exact (frame _ (by simp only [Finset.mem_union,mem_scratch,mem_rg]; omega)).trans (keys i))
  apply mid.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  simp only [byKeyWrites,Finset.mem_union] at hi ⊢
  rcases hi with h | h | h
  · exact Or.inl h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

#print axioms byKey_run

end Narrow
end CVPRelease.BucketJoint
