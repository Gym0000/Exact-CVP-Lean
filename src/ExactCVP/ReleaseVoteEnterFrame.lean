import ExactCVP.ReleaseVoteEnterBounds

/-!
# Ordered buffers and the stable part of the walk

The same frame applies inside the two texts and at their common return.
The smaller, query-dependent set also protects the unused wire suffix.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {N P base dst p F h r k : ℕ} {x : Block N} {c : WalkState.State}
  {m u : Memory} {W : Window} {q : Walk.Query P}
variable {L : ℕ}

/-- All three gaps may be zero. The clean guest bank starts at F. -/
structure Layout (N P base dst p F : ℕ) : Prop where
  low : 258 ≤ base
  tables : base + 3*N^2 ≤ dst
  fields : dst + 1 + 3*P^2 ≤ p
  wire : p + capacity P ≤ F

namespace Layout

theorem source_end (a : Layout N P base dst p F) : base + 3*(N*N) ≤ dst := by
  simpa only [pow_two] using a.tables

theorem fields_end (a : Layout N P base dst p F) : dst + OutStream.zwtCount P ≤ p := by
  simpa only [pow_two, Nat.add_assoc, OutStream.zwtCount] using a.fields

theorem dst_low (a : Layout N P base dst p F) : 257 < dst := by
  have := a.low
  have := a.tables
  omega

theorem p_low (a : Layout N P base dst p F) : 257 < p := by
  have := a.dst_low
  have := a.fields
  omega

theorem hash (a : Layout N P base dst p F) (hi : p + capacity P ≤ W.hi) :
    HashBlock.Layout W N P base dst := by
  have := a.low
  have := a.source_end
  have := a.fields_end
  exact ⟨by omega, by omega, by omega, by omega, apart_disjoint (.inl a.source_end)⟩

theorem stream (a : Layout N P base dst p F) (hi : p + capacity P ≤ W.hi) :
    OutStream.Layout W false dst p (OutStream.zwtCount P) (OutStream.zwtWidth P) :=
  OutStream.Layout.of_apart a.dst_low a.p_low
    (a.fields_end.trans ((Nat.le_add_right ..).trans hi)) hi (.inl a.fields_end)

theorem fits (a : Layout N P base dst p F) (legal : Walk.Valid q) :
    p + 1 + (Signed.wire q).length ≤ F := by
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (wire_fits legal) p).trans a.wire

end Layout

/-- Exact buffer extents and the two programs' precise register sets. -/
def writes (dst p : ℕ) (q : Walk.Query P) : Finset ℕ :=
  HashBlock.writes dst P ∪ OutStream.writes p (1+(Signed.wire q).length)

/-- A single allowance for every request at this site, independent of the
encoded edges, height, multiplier, replies and actual wire length. -/
def allowance (dst p P : ℕ) : Finset ℕ :=
  HashBlock.writes dst P ∪ OutStream.writes p (capacity P)

theorem writes_allowed (legal : Walk.Valid q) : writes dst p q ⊆ allowance dst p P :=
  Finset.union_subset_union (Finset.Subset.refl _)
    (OutStream.writes_subset le_rfl (Nat.add_le_add_left (wire_fits legal) p))

theorem mem_allowance {i : ℕ} :
    i ∈ allowance dst p P ↔
      ((20 ≤ i ∧ i < 37) ∨ i = 40 ∨ i = 41 ∨ (200 ≤ i ∧ i ≤ 203) ∨
        (205 ≤ i ∧ i < 210) ∨ i = 256) ∨
      (dst ≤ i ∧ i < dst + OutStream.zwtCount P) ∨ (p ≤ i ∧ i < p + capacity P) := by
  rw [allowance, Finset.mem_union, HashBlock.mem_writes, OutStream.mem_writes,
    HashBlock.mem_scratch, OutStream.mem_scratch, OutStream.zwtCount]
  omega

/-- The low bank contributes exactly 29 possible write targets, including
the compiler's control word. No intervening gaps count towards storage. -/
theorem allowance_card (a : Layout N P base dst p F) :
    (allowance dst p P).card = 29 + OutStream.zwtCount P + capacity P := by
  let low := HashBlock.scratch ∪ OutStream.scratch
  have size : low.card = 29 := by decide
  have bound {i : ℕ} (hi : i ∈ low) : i ≤ 256 := by
    rw [Finset.mem_union, HashBlock.mem_scratch, OutStream.mem_scratch] at hi
    omega
  have lo := a.dst_low
  have endOfFields := a.fields_end
  have first : Disjoint low (rg dst (OutStream.zwtCount P)) := by
    apply Finset.disjoint_left.mpr
    intro i il ir
    have := bound il
    have := (mem_rg.mp ir).1
    omega
  have last : Disjoint (low ∪ rg dst (OutStream.zwtCount P)) (rg p (capacity P)) := by
    refine Finset.disjoint_union_left.mpr ⟨?_, apart_disjoint (.inl endOfFields)⟩
    apply Finset.disjoint_left.mpr
    intro i il ir
    have := bound il
    have := (mem_rg.mp ir).1
    omega
  have split : allowance dst p P = low ∪ rg dst (OutStream.zwtCount P) ∪ rg p (capacity P) := by
    unfold allowance HashBlock.writes OutStream.writes low
    ac_rfl
  rw [split, Finset.card_union_of_disjoint last, Finset.card_union_of_disjoint first, size]
  simp [rg]

/-- The physical input, including the four real pointers and counters.
There is no input at the reload destination 228. -/
structure Resident (x : Block N) (P base dst h r : ℕ) (c : WalkState.State)
    (p F L : ℕ) (m : Memory) : Prop where
  encoded : BlockABI.Encoded m base x
  fixed : WalkState.Fixed m N P base dst h r
  cursor : c.At h P m
  dest : m 204 = (p : ℤ)
  rounds : m 218 = (L : ℤ)
  ptr : m 219 = (p : ℤ)
  bank : m 220 = (F : ℤ)
  clean : Guest.Clean F m

/-- All data available at a pending call. -/
structure Pending (hN : 0 < N) (x : Block N) (P base dst h r : ℕ) (c : WalkState.State)
    (p F k : ℕ) (m : Memory) : Prop
    extends Resident x P base dst h r c p F (Vote.repetitions k) m where
  layout : Layout N P base dst p F
  side : 2 ≤ P
  fit : N ≤ P
  data : Fits x h
  multiplier : r < P^10 * 2^(h+3)
  valid : c.Valid h
  ask : c.phase = .ask
  legal : Walk.Valid (c.query hN x P h r)

/-- A word-by-word frame, also valid while an output is only partly written. -/
structure Preserved (m u : Memory) (N base : ℕ) : Prop where
  dest : u 204 = m 204
  registers : ∀ i : ℕ, 210 ≤ i → i ≤ 255 → u i = m i
  tables : ∀ i ∈ rg base (3*(N*N)), u i = m i

theorem preserved (a : Layout N P base dst p F) (fr : SameOutside (allowance dst p P) m u) :
    Preserved m u N base := by
  have := a.low
  have := a.source_end
  have := a.fields_end
  refine ⟨fr 204 (by rw [mem_allowance]; omega),
    fun i lo hi => fr i (by rw [mem_allowance]; omega), ?_⟩
  intro i hi
  rw [mem_rg] at hi
  exact fr i (by rw [mem_allowance]; omega)

theorem Preserved.encoded (saved : Preserved m u N base) (enc : BlockABI.Encoded m base x) :
    BlockABI.Encoded u base x := by
  have cell (b : ℕ) (lo : base ≤ b) (hi : b ≤ base+N*N+N*N) (i j : Fin N) :
      u (b+i.val*N+j.val) = m (b+i.val*N+j.val) := by
    have := Edge.flat_bound i j
    exact saved.tables _ (mem_rg.mpr ⟨by omega, by omega⟩)
  exact ⟨fun i j => (cell base le_rfl (by omega) i j).trans (enc.1 i j),
    fun i j => (cell (base+N*N) (by omega) (by omega) i j).trans (enc.2.1 i j),
    fun i j => (cell (base+N*N+N*N) (by omega) le_rfl i j).trans (enc.2.2 i j)⟩

theorem clean_of_frame (a : Layout N P base dst p F) (fr : SameOutside (allowance dst p P) m u)
    (bank : Guest.Clean F m) : Guest.Clean F u := by
  have := a.p_low
  have := a.fields_end
  have := a.wire
  intro i hi
  exact (fr i (by rw [mem_allowance]; omega)).trans (bank i hi)

theorem Resident.keep (res : Resident x P base dst h r c p F L m)
    (a : Layout N P base dst p F) (fr : SameOutside (allowance dst p P) m u) :
    Resident x P base dst h r c p F L u := by
  have saved := preserved a fr
  have reg := saved.registers
  refine ⟨saved.encoded res.encoded, ?_, ?_, saved.dest.trans res.dest,
    (reg 218 (by decide) (by decide)).trans res.rounds,
    (reg 219 (by decide) (by decide)).trans res.ptr,
    (reg 220 (by decide) (by decide)).trans res.bank, clean_of_frame a fr res.clean⟩
  · obtain ⟨a1,a2,a3,a4,a5,a6⟩ := res.fixed
    constructor <;> apply Eq.trans (reg _ (by decide) (by decide)) <;> assumption
  · obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := res.cursor
    constructor <;> apply Eq.trans (reg _ (by decide) (by decide)) <;> assumption

theorem unused (a : Layout N P base dst p F) (fr : SameOutside (writes dst p q) m u)
    (i : ℕ) (hi : p + 1 + (Signed.wire q).length ≤ i) : u i = m i := by
  have := a.p_low
  have := a.fields_end
  apply fr
  rw [writes, Finset.mem_union, HashBlock.writes, Finset.mem_union, mem_rg,
    HashBlock.mem_scratch, OutStream.mem_writes, OutStream.mem_scratch]
  omega

/-- A caller can place the fields and wire consecutively at the very
end of the source tables. No gap is needed before the guest bank. -/
theorem packed (low : 258 ≤ base) (room : base + storage N P ≤ F) :
    Layout N P base (base + 3*N^2) (base + 3*N^2 + OutStream.zwtCount P) F := by
  unfold storage at room
  refine ⟨low, le_rfl, ?_, by omega⟩
  rw [OutStream.zwtCount, pow_two P]
  omega

theorem layout_iff :
    (∃ dst p, Layout N P base dst p F) ↔ 258 ≤ base ∧ base + storage N P ≤ F := by
  constructor
  · rintro ⟨dst, p, a⟩
    have := a.tables
    have := a.fields_end
    have := a.wire
    exact ⟨a.low, by unfold storage; omega⟩
  · rintro ⟨low, room⟩
    exact ⟨_, _, packed low room⟩

/-- Source words, both reservations and all possible scratch writes.
Arbitrary gaps in a caller's layout do not affect this count. -/
theorem footprint_le (a : Layout N P base dst p F) (hp : 2 ≤ P) (fit : N ≤ P) :
    3*N^2 + (allowance dst p P).card ≤ 29 + 104 * P^2 * (1+P.log2) := by
  have bound := storage_le hp fit
  unfold storage at bound
  rw [allowance_card a]
  omega

private theorem table_bits {A : Fin N → Fin N → ℕ}
    (table : Edge.TableAt m base (fun i j => (A i j : ℤ)))
    (bound : ∀ i j, A i j < 2^h) : Edge.RegionFits m base (N*N) h := by
  intro i hi
  have eq := Edge.tableAt_iff_flat.mp table ⟨i, hi⟩
  change m (base+i) = _ at eq
  rw [eq]
  exact Nat.size_le.mpr (bound _ _)

/-- A bound on the actual contiguous source words, including the CA
orientation that will be transposed during generation. -/
theorem encoded_bits (enc : BlockABI.Encoded m base x) (hx : Fits x h) :
    Edge.RegionFits m base (3*N^2) h := by
  have ab := table_bits (A := x.ab) enc.1 (fun i j => (hx i j).1)
  have bc := table_bits (A := x.bc) enc.2.1 (fun i j => (hx i j).2.1)
  have ca := table_bits (A := x.ca) enc.2.2 (fun i j => (hx i j).2.2)
  intro i hi
  rw [pow_two] at hi
  by_cases first : i < N*N
  · exact ab i first
  by_cases second : i < N*N+N*N
  · rw [show base+i = base+N*N+(i-N*N) by omega]
    exact bc _ (by omega)
  · rw [show base+i = base+N*N+N*N+(i-(N*N+N*N)) by omega]
    exact ca _ (by omega)

/-- The magnitudes in the source, the walk control words and the three
addresses read by entry. The caller's vote count and bank boundary are
preserved without any magnitude constraint on either word. -/
theorem Pending.input_bits {hN : 0 < N} (b : Pending hN x P base dst h r c p F k m) :
    Edge.RegionFits m base (3*N^2) h ∧
    ∀ i, i = 204 ∨ (210 ≤ i ∧ i ≤ 215) ∨ (240 ≤ i ∧ i ≤ 249) ∨ i = 255 →
      bits (m i) ≤ max (WalkState.width h P) p.size := by
  refine ⟨encoded_bits b.encoded b.data, ?_⟩
  rintro i (rfl | ⟨lo, hi⟩ | ctrl)
  · rw [b.dest]
    exact le_max_right _ _
  · have := b.layout.tables
    have := b.layout.fields
    exact (b.fixed.bits_le b.fit b.multiplier i lo hi).trans
      (max_le_max_left _ (max_le (Nat.size_le_size (by omega)) (Nat.size_le_size (by omega))))
  · exact le_max_of_le_left (b.cursor.bits_le b.valid b.side i ctrl)

end CVPRelease.VoteEnter
