import ExactCVP.ReleaseShiftBlockPass

/-!
# Resident signed block normalization

The same two-pass square text runs on AB, BC and CA, in storage order.
The stride of the low digit starts at N² and is divided by N twice.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {src base N w : ℕ} {A B C : HighBits.Edge N}

/-- Both arrays may meet the upper endpoint and may be adjacent, in either order. -/
structure Layout (W : Window) (src base N : ℕ) : Prop where
  srcHigh : 256 < src
  baseHigh : 256 < base
  srcEnd : src + 3*(N*N) ≤ W.hi
  baseEnd : base + 3*(N*N) ≤ W.hi
  free : Disjoint (rg src (3*(N*N))) (rg base (3*(N*N)))

structure Registers (src base N : ℕ) (m : Memory) : Prop where
  dim : m 210 = (N : ℤ)
  srcPtr : m 254 = (src : ℤ)
  basePtr : m 212 = (base : ℤ)

def normalizeText : Text :=
  .seq (block startOps) (.seq passText (.seq passText squareText))

def normalizeTicks (N : ℕ) : ℕ := 4 + (passTicks N + (passTicks N + squareTicks N))

theorem normalize_rate (N : ℕ) : normalizeTicks N = 117 * (N*N) + 42 := by
  unfold normalizeTicks passTicks
  rw [square_rate]
  omega

def normalizeWrites (base N : ℕ) : Finset ℕ := scratch ∪ rg base (3*(N*N))

theorem mem_normalizeWrites {r : ℕ} : r ∈ normalizeWrites base N ↔
    ((20 ≤ r ∧ r < 36) ∨ r = 256) ∨ base ≤ r ∧ r < base+3*(N*N) := by
  rw [normalizeWrites, Finset.mem_union, mem_scratch, mem_rg]

theorem Layout.pair (l : Layout W src base N) {p q : ℕ} (ps : src ≤ p)
    (pe : p+N*N ≤ src+3*(N*N)) (qs : base ≤ q) (qe : q+N*N ≤ base+3*(N*N)) :
    Pair W p q N :=
  ⟨⟨l.srcHigh.trans_le ps, pe.trans l.srcEnd⟩, ⟨l.baseHigh.trans_le qs, qe.trans l.baseEnd⟩,
    Disjoint.mono (rg_subset ps pe) (rg_subset qs qe) l.free⟩

theorem Layout.pairs (l : Layout W src base N) :
    Pair W src base N ∧ Pair W (src+N*N) (base+N*N) N ∧
    Pair W (src+N*N+N*N) (base+N*N+N*N) N := by
  refine ⟨l.pair le_rfl ?_ le_rfl ?_, l.pair ?_ ?_ ?_ ?_, l.pair ?_ ?_ ?_ ?_⟩ <;> omega

theorem pass_sub {q : ℕ} (lo : base ≤ q) (hi : q+N*N ≤ base+3*(N*N)) :
    passWrites q N ⊆ normalizeWrites base N := by
  intro r hr
  rw [mem_passWrites] at hr
  rw [mem_normalizeWrites]
  omega

theorem signed_frame (h : BlockABI.SignedAt m src A B C)
    (same : ∀ r ∈ rg src (3*(N*N)), u r = m r) : BlockABI.SignedAt u src A B C := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact (same _ (by rw [mem_rg]; have := Edge.flat_bound i j; omega)).trans (h.1 i j)
  · intro i j
    exact (same _ (by rw [mem_rg]; have := Edge.flat_bound i j; omega)).trans (h.2.1 i j)
  · intro i j
    exact (same _ (by rw [mem_rg]; have := Edge.flat_bound i j; omega)).trans (h.2.2 i j)

theorem Layout.keep (l : Layout W src base N) (fr : SameOutside (normalizeWrites base N) m u)
    (h : BlockABI.SignedAt m src A B C) : BlockABI.SignedAt u src A B C := by
  have same (r : ℕ) (hr : r ∈ rg src (3*(N*N))) : u r = m r := by
    have no := Finset.disjoint_left.mp l.free hr
    rw [mem_rg] at hr no
    have := l.srcHigh
    exact fr _ (by rw [mem_normalizeWrites]; omega)
  exact signed_frame h same

/-- Before the setup counters, the exact maximum is available in register 35. -/
structure Normalized (base w : ℕ) (A B C : HighBits.Edge N) (m : Memory) : Prop where
  encoded : BlockABI.Encoded m base (encode A B C)
  peak : m 35 = (highest (encode A B C) : ℤ)
  small : (highest (encode A B C)).size ≤ edgeWidth w N

private theorem join_peaks {a b c : ℕ}
    (ha : ∀ t, a ≤ t ↔ 0 ≤ t ∧ ∀ i j, digit A (N*N) i j ≤ t)
    (hb : ∀ t, b ≤ t ↔ a ≤ t ∧ ∀ i j, digit B N i j ≤ t)
    (hc : ∀ t, c ≤ t ↔ b ≤ t ∧ ∀ i j, digit C 1 i j ≤ t) :
    c = highest (encode A B C) := by
  apply eq_of_forall_ge_iff
  intro t
  rw [hc, hb, ha, highest_le_iff]
  simp only [encode, digit, pow_two, mul_one, Nat.zero_le, true_and, and_assoc]

private theorem assemble {a b : ℕ}
    (va : Edge.TableAt m base (fun i j => (digit A (N*N) i j : ℤ)))
    (vb : Edge.TableAt m (base+N*N) (fun i j => (digit B N i j : ℤ)))
    (vc : Written (base+N*N+N*N) C 1 w b m)
    (ha : ∀ t, a ≤ t ↔ 0 ≤ t ∧ ∀ i j, digit A (N*N) i j ≤ t)
    (hb : ∀ t, b ≤ t ↔ a ≤ t ∧ ∀ i j, digit B N i j ≤ t) :
    Normalized base w A B C m := by
  obtain ⟨c,peak,wc,hc⟩ := vc.peak
  have eq := join_peaks ha hb hc
  refine ⟨⟨?_,vb,?_⟩, eq ▸ peak, eq ▸ wc⟩
  · simpa only [encode, digit, pow_two] using va
  · simpa only [encode, digit, mul_one] using vc.table

theorem normalize_checked (pos : 0 < N) (l : Layout W src base N) (r : Registers src base N m)
    (input : BlockABI.SignedAt m src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C)
    (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Checked W normalizeText m (normalizeTicks N) (normalizeWrites base N)
      (Normalized base w A B C) := by
  obtain ⟨la,lb,lc⟩ := l.pairs
  have subA : passWrites base N ⊆ normalizeWrites base N := pass_sub le_rfl (by omega)
  have subB : passWrites (base+N*N) N ⊆ normalizeWrites base N := pass_sub (by omega) (by omega)
  have subC : passWrites (base+N*N+N*N) N ⊆ normalizeWrites base N :=
    pass_sub (by omega) (by omega)
  have init := start_run la r.dim r.srcPtr r.basePtr
  have first : Checked W (block startOps) m 4 (normalizeWrites base N)
      (fun s => Cursor src base N (N*N) s ∧ s 35 = 0) :=
    init.mono Finset.subset_union_left le_rfl (fun _ _ v => v)
  refine first.seq_same (j := passTicks N + (passTicks N + squareTicks N)) ?_
  rintro s fr ⟨start,zero⟩
  have ins := l.keep fr input
  have pa := pass_run (a := 0) pos la start ins.1 zero (Nat.zero_le _) fa le_rfl wide
  have stepA : Checked W passText s (passTicks N) (normalizeWrites base N)
      (fun t => Written base A (N*N) w 0 t ∧ Cursor (src+N*N) (base+N*N) N N t) := by
    rw [Nat.mul_div_cancel _ pos] at pa
    exact pa.mono subA le_rfl (fun _ _ v => v)
  refine stepA.seq_same (j := passTicks N + squareTicks N) ?_
  rintro t ft ⟨va,next⟩
  have intab := l.keep ft ins
  obtain ⟨a,pa,wa,ha⟩ := va.peak
  have pb := pass_run pos lb next intab.2.1 pa wa fb (Nat.le_mul_self N) wide
  have stepB : Checked W passText t (passTicks N) (normalizeWrites base N)
      (fun v => Written (base+N*N) B N w a v ∧ Cursor (src+N*N+N*N) (base+N*N+N*N) N 1 v ∧
        Edge.TableAt v base (fun i j => (digit A (N*N) i j : ℤ))) := by
    rw [Nat.div_self pos] at pb
    exact pb.mono subB le_rfl fun _ keep h =>
      ⟨h.1,h.2,keep_pass l.baseHigh (apart_disjoint (.inl le_rfl)) keep va.table⟩
  refine stepB.seq_same (j := squareTicks N) ?_
  rintro v fv ⟨vb,last,ta⟩
  have cin := (l.keep fv intab).2.2
  obtain ⟨b,pb,wb,hb⟩ := vb.peak
  have pc := square_run pos lc (last.params cin) pb wb fc (Nat.mul_pos pos pos) wide
  apply pc.mono ((square_sub ..).trans subC) le_rfl
  intro z keep vc
  have frame := frame_mono keep (square_sub ..)
  exact assemble (keep_pass l.baseHigh (apart_disjoint (.inl (by omega))) frame ta)
    (keep_pass lb.dst.high (apart_disjoint (.inl le_rfl)) frame vb.table) vc ha hb

/-- Standalone normalization for a caller that needs the encoded
squares and maximum before computing the remaining setup fields. -/
theorem normalize_run (pos : 0 < N) (l : Layout W src base N) (r : Registers src base N m)
    (input : BlockABI.SignedAt m src A B C)
    (fa : Edge.FitsTable w A) (fb : Edge.FitsTable w B) (fc : Edge.FitsTable w C)
    (wide : edgeWidth w N + 1 ≤ (W.env 0).width) :
    Runs W normalizeText m (normalizeTicks N) (normalizeWrites base N)
      (Normalized base w A B C) :=
  (normalize_checked pos l r input fa fb fc wide).runs

#print axioms normalizeText
#print axioms normalize_run

end CVPRelease.ShiftBlock
