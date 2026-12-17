import ExactCVP.ReleaseWeightJoinScore

/-! # From cleared projected data to a weighted cumulative array -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

open GramScale (common numerator)
open ScalarBounds (ratBits)

variable {W : Window} {s u : Memory} {p m n k w e f b o N h : ℕ} {B : Basis m n}
  {t : Fin m → ℚ} {xs : List (Coeff (n-k))} {Q : ℚ} {D : ℤ} {v : Fin N → Fraction}

def tailWrites (o N : ℕ) :=
  packWrites o N ∪ WeighAll.fullWrites (weights o N) (sums o N) N

theorem keep_ptr (a : Area W o N) (fr : SameOutside (tailWrites o N) s u) : u 224 = s 224 := by
  have := a.high
  apply fr
  simp only [tailWrites, packWrites, Finset.mem_union, mem_installWrites, mem_loopWrites,
    WeighAll.fullWrites, WeighAll.mem_writes, mem_rg, sums, weights, pairs]
  omega

theorem Raw.after_full (raw : Raw o v s) (a : Area W o N)
    (fr : SameOutside (WeighAll.fullWrites (weights o N) (sums o N) N) s u) :
    Raw o v u := by
  have := a.high
  intro i
  refine (WeighAll.full_high_frame fr (o+i.val) (by omega) ?_).trans (raw i)
  simp only [Finset.mem_union, mem_rg, sums, weights, pairs]
  omega

/-- The intermediate interface of this lemma is discharged by score_run below. -/
theorem finish_run (a : Area W o N) (hd : Header p m h N D Q b s)
    (src : s 216 = (o : ℤ)) (raw : Raw o v s) (same : ∀ i, ((v i).den : ℤ) = D*D)
    (pos : 0 < N) (hq : 0 < Q) (hb : 0 < b)
    (wd : bits D ≤ e) (hf : ratBits Q ≤ f)
    (fields : ∀ i, WeighAll.fieldBits (v i) ≤ pairWidth w m h e)
    (wide : width w m h e f b ≤ W.width) :
    Runs W (.seq packText WeighAll.fullText) s (packTicks N + WeighAll.fullTicks N b)
      (tailWrites o N) (fun z => Raw o v z ∧
        WeighAll.FullResult (pairs o N) (weights o N) (sums o N) b v pos (Fraction.ofRat Q) z) := by
  have lim : 2*pairWidth w m h e+f+1+b ≤ (W.env 0).width :=
    (WeighAll.width_small ..).trans (wide.trans (by simp only [Window.env]; omega))
  have le : 2*e ≤ pairWidth w m h e := le_max_right ..
  apply (pack_run a hd src raw same (wd.trans (by omega)) (by omega)
    (fun i => (fields i).trans (by omega))).seq
  intro z _ ready
  have hq' : 0 < (Fraction.ofRat Q).value := by simpa using hq
  apply (WeighAll.full_runs a.layout wide pos hq' fields hf hb ready.input ready.addr).result
  exact fun _ fr out => ⟨ready.raw.after_full a fr, out⟩

/-- The header, input arrays and physical row pointer coexist with the scores,
their interleaving, the observed minimum, weights, cumulative array and total. -/
structure Result (p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (n-k))) (pos : 0 < xs.length) (Q : ℚ) (b : ℕ) (s : Memory) : Prop where
  entry : Input p B t k xs Q b s
  rowPtr : s 224 = (rowBase p m (n-k) : ℤ)
  raw : Raw (scoreBase p m (n-k) xs.length) (Weighted.input B t k xs.get) s
  built : let o := scoreBase p m (n-k) xs.length
          WeighAll.FullResult (pairs o xs.length) (weights o xs.length) (sums o xs.length)
            b (Weighted.input B t k xs.get) pos (Fraction.ofRat Q) s

/-- A complete call at any positive precision. The only memory premise is Input. -/
theorem runs (full : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (pos : 0 < xs.length) (hq : 0 < Q) (hb : 0 < b)
    (high : 258 ≤ p) (top : limit (scoreBase p m (n-k) xs.length) xs.length ≤ W.hi)
    (size : Bounds B t k xs Q w e f) (wide : width w m (n-k) e f b ≤ W.width)
    (entry : Input p B t k xs Q b s) :
    Runs W text s (ticks m (n-k) xs.length b)
      (writes (scoreBase p m (n-k) xs.length) xs.length) (Result p B t k xs pos Q b) := by
  have a : Area W (scoreBase p m (n-k) xs.length) xs.length :=
    ⟨(score_layout high top).outHigh, top⟩
  have small := (WeighAll.width_small (pairWidth w m (n-k) e) f b).trans wide
  have sw : ScoreRAM.scoreWidth w m (n-k) ≤ (W.env 0).width := by
    have le : ScoreRAM.scoreWidth w m (n-k) ≤ pairWidth w m (n-k) e := le_max_left ..
    simp only [Window.env]
    omega
  apply (score_run full hk pos high top size sw entry).seq
  intro y fr res
  have kept := entry.keep high (fr.mono (prepare_sub ..))
  apply (finish_run a kept.header res.base res.raw
    (fun i => (Weighted.input_spec B t full hk xs.get i).2) pos hq hb size.scale size.variance
    (res.fields full hk size.scale) wide).result
  rintro z g ⟨raw, built⟩
  exact ⟨entry.keep high (fr.union_trans g), (keep_ptr a g).trans res.ptr, raw, built⟩

variable {pos : 0 < xs.length}

/-- Every packed pair is unreduced, including zero numerators. -/
theorem Result.fields (r : Result p B t k xs pos Q b s)
    (full : LinearIndependent ℚ B.col) (hk : k ≤ n) (i : Fin xs.length) :
    let o := scoreBase p m (n-k) xs.length
    let D := common B t k
    s (o+i.val) = numerator B t k (xs.get i) ∧
    s (pairs o xs.length+2*i.val) = numerator B t k (xs.get i) ∧
    s (pairs o xs.length+2*i.val+1) = D*D := by
  obtain ⟨num, den⟩ := Weighted.input_spec B t full hk xs.get i
  have input := r.built.table.inputs
  exact ⟨(r.raw i).trans num, (input.num i).trans num, (input.den i).trans den⟩

/-- Pointers for subsequent charged access. No inspection of the table is needed. -/
theorem Result.pointers (r : Result p B t k xs pos Q b s) :
    let o := scoreBase p m (n-k) xs.length
    s 220 = (pairs o xs.length : ℤ) ∧ s 221 = (xs.length : ℤ) ∧
    s 222 = (weights o xs.length : ℤ) ∧ s 223 = (sums o xs.length : ℤ) ∧
    s 224 = (rowBase p m (n-k) : ℤ) ∧ s 231 = ((n-k : ℕ) : ℤ) :=
  ⟨r.built.table.inputs.base, r.built.table.inputs.count, r.built.table.inputs.destination,
    r.built.address, r.rowPtr, r.entry.header.stride⟩

theorem Result.child (r : Result p B t k xs pos Q b s) (i : Fin xs.length) (j : Fin (n-k)) :
    s ((s 224).toNat+i.val*(s 231).toNat+j.val) = xs.get i j := by
  rw [r.rowPtr, r.entry.header.stride, Int.toNat_natCast, Int.toNat_natCast]
  exact r.entry.children i j

/-- Widths of the returned values, including the minimum and all five words per ID. -/
structure DataBits (o N m h w e b : ℕ) (s : Memory) : Prop where
  minimumNum : bits (s 215) ≤ ScoreRAM.scoreWidth w m h
  minimumDen : bits (s 216) ≤ 2*e
  total : bits (s 25) ≤ b+1+addressBits N
  cells : ∀ i : Fin N, bits (s (o+i.val)) ≤ ScoreRAM.scoreWidth w m h ∧
    bits (s (pairs o N+2*i.val)) ≤ ScoreRAM.scoreWidth w m h ∧
    bits (s (pairs o N+2*i.val+1)) ≤ 2*e ∧
    bits (s (weights o N+i.val)) ≤ b+1 ∧
    bits (s (sums o N+i.val)) ≤ b+1+addressBits N

theorem Result.data_bits (r : Result p B t k xs pos Q b s)
    (full : LinearIndependent ℚ B.col) (hk : k ≤ n) (hq : 0 < Q)
    (size : Bounds B t k xs Q w e f) :
    DataBits (scoreBase p m (n-k) xs.length) xs.length m (n-k) w e b s := by
  let v := Weighted.input B t k xs.get
  have hv (i : Fin xs.length) : bits (v i).num ≤ ScoreRAM.scoreWidth w m (n-k) := by
    rw [show (v i).num = numerator B t k (xs.get i) from
      (Weighted.input_spec B t full hk xs.get i).1, ← Weighted.score_eq]
    exact ScoreRAM.score_bits size.matrix size.target (size.children i)
  have hd (i : Fin xs.length) : bits ((v i).den : ℤ) ≤ 2*e := by
    rw [show ((v i).den : ℤ) = Weighted.divisor B t k from
      (Weighted.input_spec B t full hk xs.get i).2]
    exact square_bits size.scale
  have hq' : 0 < (Fraction.ofRat Q).value := by simpa using hq
  obtain ⟨_, cert⟩ := r.built.sums
  have sumsBound := cert.data_bits (WeighAll.weights_bound v pos _ b hq')
  rw [WeighAll.length_weights] at sumsBound
  obtain ⟨j, best, _⟩ := r.built.table.best
  refine ⟨by rw [best.num]; exact hv j, by rw [best.den]; exact hd j, sumsBound.1, ?_⟩
  intro i
  rw [r.raw i, r.built.table.inputs.num i, r.built.table.inputs.den i, r.built.table.cell i]
  exact ⟨hv i, hv i, hd i, IntegerTable.lookup_size _ pos _ b hq' i, sumsBound.2 _ i.isLt⟩

#print axioms keep_ptr
#print axioms Raw.after_full
#print axioms Result.data_bits
#print axioms finish_run
#print axioms runs
#print axioms Result.fields
#print axioms Result.pointers
#print axioms Result.child
end CVPRelease.WeightJoin
