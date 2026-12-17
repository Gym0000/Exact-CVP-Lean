import ExactCVP.ReleaseShearRAMDot

/-! # Canonical reduction and the strict upper-triangular branch -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CenterRAM (Reduced)
variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

/-- Intersect the library temporary guarantee with the decoded targets
of the very same normalization path. This removes 222 and 223 from the
latter and the caller's live registers from the former. -/
theorem norm_trace {k : ℕ} (t : RSA.RAM.Lib.Scalar.Trace W temps
    RSA.RAM.Lib.Scalar.normCore m u k) :
    RSA.RAM.Lib.Scalar.Trace W (bankSet 60) CenterRAM.normalize m u k := by
  have path : Steps W CenterRAM.normalize m u k := t.steps
  have small := CenterRAM.checked_prefix CenterRAM.normalize_checked path
  refine ⟨path, ?_⟩
  intro P s hm live code j hj z hz hl op fetch a hit
  have h := small P s hm live code j hj z hz hl op fetch a hit
  have g := t.prefixIn P s hm live code j hj z hz hl op fetch a hit
  rw [CenterRAM.mem_writes] at h
  rw [mem_temps] at g
  rw [mem_bankSet]
  omega

theorem reduce_run (b : Bounds W p x w) {z : ℤ}
    (num : m 20 = z) (den : m 21 = x.divisor) (sz : bits z ≤ width n w) :
    Runs W CenterRAM.normalize m (22 + 12*width n w) (bankSet 60)
      (Reduced (LevelReuse.div z x.divisor) (width n w)) := by
  obtain ⟨u,k,t,hk,hn,hd,wn,wd⟩ := RSA.RAM.Lib.Scalar.normCore_run z x.divisor
    (width n w) num den b.layout.room sz b.fits.den (by unfold width; omega) b.word
  have tight := norm_trace t
  rw [LevelReuse.div_eq]
  exact ⟨u,k,tight.steps,hk,⟨hn,hd,wn,wd⟩,tight.frame,tight.prefixIn⟩

theorem normalize_run (b : Bounds W p x w) {z : ℤ}
    (num : m 20 = z) (den : m 60 = x.divisor) (zero : m 65 = 0)
    (sz : bits z ≤ width n w) :
    Runs W normalize m (normTicks n w) (bankSet 60)
      (Reduced (LevelReuse.div z x.divisor) (width n w)) := by
  have copy : Runs W (block [.add r[21] r[60] r[65]]) m 1 (bankSet 60)
      (fun u => u 20 = z ∧ u 21 = x.divisor) := by
    refine Runs.block _ ?_ ?_ ⟨?_, ?_⟩
    · have room := b.layout.room
      have wd := b.fits.den.trans b.word
      simp [safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses, operands, den, zero]
      omega
    · simp [writesIn, writeAddress, Named.Op.lower]
    all_goals simp [evalBlock, Named.Op.lower, eval, Finsupp.update_apply, num, den, zero]
  exact copy.seq_same fun _ _ h => reduce_run b h.1 h.2 sz

/-- The live row registers survive both the scan and reduction. -/
structure Live (p : Pointers) (x : Row n) (m : Memory) : Prop extends Active p x m where
  den : m 60 = x.divisor
  one : m 64 = 1
  zero : m 65 = 0

theorem Live.keep (d : Live p x m) (b : Layout W n p) (fr : SameOutside (bankSet 60) m u) :
    Live p x u :=
  ⟨d.toActive.keep b (by decide) fr, (fr _ (by simp)).trans d.den,
    (fr _ (by simp)).trans d.one, (fr _ (by simp)).trans d.zero⟩

theorem positive_run (b : Bounds W p x w) (d : Live p x m) (j : Fin n)
    (col : m 62 = (j.val : ℤ)) :
    Runs W (.seq dotText normalize) m (dotTicks n + normTicks n w) (bankSet 60)
      (Reduced (LevelReuse.div (x.dot j) x.divisor) (width n w)) := by
  apply (dot_run b d.toActive j col d.one).seq_same
  intro u fr value
  have kept := d.keep b.layout fr
  exact normalize_run b value kept.den kept.zero (b.fits.dot j)

theorem zero_run (b : Bounds W p x w) (m : Memory) :
    Runs W (block zeroOps) m 2 (bankSet 60) (Reduced RationalChart.Exact.zero (width n w)) := by
  have one : 1 ≤ width n w := by unfold width; omega
  have room := b.layout.room
  have wide := one.trans b.word
  refine Runs.block zeroOps ?_ ?_ ⟨?_, ?_, ?_, ?_⟩
  · simp [zeroOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses, operands]
    omega
  · simp [zeroOps, writesIn, writeAddress, Named.Op.lower]
  all_goals simp [zeroOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    RationalChart.Exact.zero, one]

theorem choose_run (b : Bounds W p x w) (d : Live p x m) (j : Fin n)
    (col : m 62 = (j.val : ℤ)) (cmp : m 56 = (j.val : ℤ) - x.i.val) :
    Runs W choose m (1 + (dotTicks n + normTicks n w)) (bankSet 60)
      (Reduced (x.coeff j) (width n w)) := by
  have word : bits (m 56) ≤ (W.env 0).width := by
    have lim := b.layout.len
    have h : (m 56).natAbs ≤ W.hi := by omega
    exact (Nat.size_le_size h).trans (address_word (w := W) le_rfl)
  by_cases lt : x.i.val < j.val
  · obtain ⟨u,k,t,hk,out,fr,pre⟩ := positive_run b d j col
    have tr : Build.Trace W (bankSet 60) choose m u (1+k) :=
      Build.Trace.ifPos (r := r[56]) (by change 0 < m 56; omega)
        b.layout.room word ⟨t,fr,pre⟩
    rw [Row.coeff, ite_eq_left lt]
    exact ⟨_,_,tr.steps,by omega,out,tr.frame,tr.writes⟩
  · obtain ⟨u,k,t,hk,out,fr,pre⟩ := zero_run b m
    have tr : Build.Trace W (bankSet 60) choose m (u.update ctl 1) (1+k+2) :=
      Build.Trace.ifNonpos (r := r[56]) (by change ¬ 0 < m 56; omega)
        b.layout.room word (control 60) ⟨t,fr,pre⟩
    rw [Row.coeff, ite_eq_right lt]
    have keep : Reduced RationalChart.Exact.zero (width n w) (u.update ctl 1) := by
      refine ⟨?_,?_,?_,?_⟩
      all_goals simp only [show ctl = 256 from rfl, Finsupp.update_apply, ite_eq_right (by decide : 20 ≠ 256),
        ite_eq_right (by decide : 21 ≠ 256)]; first
          | exact out.num
          | exact out.den
          | exact out.numBits
          | exact out.denBits
    exact ⟨_,_,tr.steps,by unfold dotTicks; omega,keep,tr.frame,tr.writes⟩

theorem coefficient_run (b : Bounds W p x w) (d : Live p x m) (j : Fin n)
    (col : m 62 = (j.val : ℤ)) :
    Runs W coefficient m (coeffTicks n w) (bankSet 60) (Reduced (x.coeff j) (width n w)) := by
  have cmp : Runs W (block compareOps) m 1 (bankSet 60)
      (fun u => u 56 = (j.val : ℤ) - x.i.val) := by
    refine Runs.block compareOps ?_ ?_ ?_
    · have room := b.layout.room
      have wi := address_word (w := W) (x.i.isLt.le.trans b.layout.len)
      have wj := address_word (w := W) (j.isLt.le.trans b.layout.len)
      simp at wi wj
      simp [compareOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses,
        operands, col, d.index]
      omega
    · simp [compareOps, writesIn, writeAddress, Named.Op.lower]
    · simp [compareOps, evalBlock, Named.Op.lower, eval, col, d.index]
  exact cmp.seq_same fun _ fr h =>
    choose_run b (d.keep b.layout fr) j ((fr _ (by simp)).trans col) h

#print axioms normalize_run
#print axioms coefficient_run
end CVPRelease.ShearRAM
