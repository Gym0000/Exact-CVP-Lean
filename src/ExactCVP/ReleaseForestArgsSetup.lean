import ExactCVP.ReleaseForestArgsText

/-! Preparation from raw rank, including the physical length loop and Euclidean division. -/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Algorithm (bits_add_bound bits_sub_bound bits_mul_bound)

variable {x : Args} {W : Window} {m u : Mem}

theorem Room.small (r : Room x W) {k : ℕ} (hk : k ≤ 32*x.scale) :
    k ≤ (W.env 0).width := hk.trans r.wide

theorem Room.literal (r : Room x W) {k : ℕ} (hk : k ≤ 256) :
    bits (k : ℤ) ≤ (W.env 0).width :=
  address_word (hk.trans r.hi.le)

theorem Room.nat (r : Room x W) {k : ℕ} (hk : k ≤ 32*x.scale) :
    addressBits k ≤ (W.env 0).width := (Setup.size_self k).trans (r.small hk)

theorem mode_le (x : Args) : x.aux.toNat ≤ 1 := by cases x.aux <;> decide

theorem Exact.join {s t : Text} {i j : ℕ} {E F : Finset ℕ} {P Q : Mem → Prop}
    (h : Exact W s m i E P)
    (next : ∀ v, SameOutside E m v → P v → Exact W t v j F Q) :
    Exact W (.seq s t) m (i+j) (E ∪ F) Q := by
  obtain ⟨v, path, out, fr, pre⟩ := h
  obtain ⟨z, rest, value, last, pre'⟩ := next v fr out
  exact ⟨z, path.seq rest, value, fr.union_trans last, prefixIn_seq path pre pre'⟩

theorem Exact.follow {s t : Text} {i j : ℕ} {E F : Finset ℕ} {P Q : Mem → Prop}
    (h : Exact W s m i E P) (sub : E ⊆ F)
    (next : ∀ v, SameOutside E m v → P v → Exact W t v j F Q) :
    Exact W (.seq s t) m (i+j) F Q := by
  exact (h.join next).lift (Finset.union_subset sub (Finset.Subset.refl _)) (fun _ _ => id)

theorem Input.frame (a : Input x m) {E : Finset ℕ} (fr : SameOutside E m u)
    (sep : ∀ i, 140 ≤ i → i ≤ 147 → i ∉ E) : Input x u :=
  ⟨(fr 140 (sep _ le_rfl (by decide))).trans a.rank,
   (fr 141 (sep _ (by decide) (by decide))).trans a.current,
   (fr 142 (sep _ (by decide) (by decide))).trans a.depth,
   (fr 143 (sep _ (by decide) (by decide))).trans a.exponent,
   (fr 144 (sep _ (by decide) (by decide))).trans a.index,
   (fr 145 (sep _ (by decide) (by decide))).trans a.confidence,
   (fr 146 (sep _ (by decide) (by decide))).trans a.pointer,
   (fr 147 (sep _ (by decide) le_rfl)).trans a.mode⟩

theorem Ready.frame (a : Ready x m) {E : Finset ℕ} (fr : SameOutside E m u)
    (sep : ∀ i, (140 ≤ i ∧ i ≤ 147) ∨ (23 ≤ i ∧ i ≤ 26) ∨ i = 117 → i ∉ E) :
    Ready x u :=
  ⟨a.toInput.frame fr (fun i lo hi => sep _ (Or.inl ⟨lo, hi⟩)),
   (fr 117 (sep _ (by decide))).trans a.zero, (fr 23 (sep _ (by decide))).trans a.one,
   (fr 24 (sep _ (by decide))).trans a.log, (fr 25 (sep _ (by decide))).trans a.pad,
   (fr 26 (sep _ (by decide))).trans a.four⟩

def Seed (x : Args) (m : Mem) : Prop :=
  m 140 = x.n ∧ m 117 = 0 ∧ m 23 = 1 ∧ m 20 = ((2*x.n-1 : ℕ) : ℤ)

theorem seed_exact (r : Room x W) (v : x.Valid) (a : Input x m) :
    Exact W (block seedOps) m 4 setupWrites (Seed x) := by
  have hi := r.hi
  have one : bits 1 ≤ (W.env 0).width := r.literal (k := 1) (by decide)
  have zero : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have rank : addressBits x.n ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have twice := (bits_add_bound (x.n : ℤ) x.n (Setup.size_self x.n)
    (Setup.size_self x.n)).trans (r.small (by unfold Args.scale; omega))
  apply Exact.block seedOps
  · simp [seedOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, a.rank, zero, one, rank, twice]
    omega
  · simp [seedOps, writesIn, Named.Op.lower, opWrite, setupWrites]
  · have hn := v.1
    simp [Seed, seedOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, a.rank,
      Nat.cast_sub (show 1 ≤ x.n+x.n by omega), two_mul]

theorem pad_exact (r : Room x W) (v : x.Valid)
    (rank : m 140 = x.n) (zero : m 117 = 0) (one : m 23 = 1) (log : m 21 = x.ell) :
    Exact W (block padOps) m 6 setupWrites
      (fun u => u 117 = 0 ∧ u 23 = 1 ∧ u 24 = x.ell ∧ u 25 = x.w ∧
        u 26 = ((4*x.w : ℕ) : ℤ)) := by
  have hi := r.hi
  have pos := v.1
  have he := x.ell_le
  have hw := x.w_le
  have sub : (x.n : ℤ) - 1 = ((x.n-1 : ℕ) : ℤ) := by rw [Nat.cast_sub pos, Nat.cast_one]
  have div : ((x.n-1 : ℕ) : ℤ) / (x.ell : ℤ) = (((x.n-1)/x.ell : ℕ) : ℤ) := rfl
  have add : (((x.n-1)/x.ell : ℕ) : ℤ) + 1 = (x.w : ℤ) := by rw [x.w_eq v]; simp
  have w0 : bits 0 ≤ (W.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (W.env 0).width := r.literal (k := 1) (by decide)
  have w4 : bits 4 ≤ (W.env 0).width := r.literal (k := 4) (by decide)
  have wn : addressBits x.n ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have wl : addressBits x.ell ≤ (W.env 0).width := r.nat (by unfold Args.scale; omega)
  have ws : bits ((x.n:ℤ)-1) ≤ (W.env 0).width := by
    rw [sub]; exact r.nat (by unfold Args.scale; omega)
  have wd : bits (((x.n:ℤ)-1)/(x.ell:ℤ)) ≤ (W.env 0).width := by
    rw [sub, div]
    exact (Nat.size_le_size (Nat.div_le_self _ _)).trans (r.nat (by unfold Args.scale; omega))
  have wa : bits (((x.n:ℤ)-1)/(x.ell:ℤ)+1) ≤ (W.env 0).width := by
    rw [sub, div, add]; exact r.nat (by unfold Args.scale; omega)
  apply Exact.block padOps
  · simp [padOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, rank, zero, one, log, w0, w1, w4, wn, wl, ws, wd, wa]
    omega
  · simp [padOps, writesIn, Named.Op.lower, opWrite, setupWrites]
  · simp [padOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, rank, zero, one,
      log, x.w_eq v, Nat.cast_sub pos]

/-- Read n, count the bits of 2n-1, then compute the ceiling quotient. -/
theorem setup_exact (r : Room x W) (v : x.Valid) (a : Input x m) :
    Exact W setupText m (setupTicks x) setupWrites (Ready x) := by
  apply (seed_exact r v a).seq
  intro s fs hs
  obtain ⟨rank, zero, one, seed⟩ := hs
  have len := x.ell_le
  have wide : (2*x.n-1).size ≤ (W.env 0).width := by
    rw [← x.ell_eq]
    exact r.small (by unfold Args.scale; omega)
  have run := size_exact r.hi wide seed
  rw [← x.ell_eq] at run
  have sub : Setup.loopWrites ⊆ setupWrites := by
    intro i hi
    simp [Setup.loopWrites] at hi
    simp [setupWrites]
    omega
  apply run.follow sub
  intro t ft ht
  apply (pad_exact r v ((ft 140 (by decide)).trans rank) ((ft 117 (by decide)).trans zero)
    ((ft 23 (by decide)).trans one) ht).lift (Finset.Subset.refl _)
  rintro z fz ⟨z0, z1, zl, zw, z4⟩
  exact ⟨a.frame ((fs.trans (ft.mono sub)).trans fz) (by simp [setupWrites]; intros; omega),
    z0, z1, zl, zw, z4⟩

end CVPRelease.ForestArgs
