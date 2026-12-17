import ExactCVP.ReleaseShiftBlockBounds

/-!
# Reading a flat square and finding its signed minimum

Registers 30 and 210 hold the source and the dimension. Register 34 is
seeded from the first physical word. The countdown then examines every
word, so no sentinel, sign promise or unique minimum is needed.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m u : Memory} {p q N w : ℕ} {A : HighBits.Edge N}

structure Region (W : Window) (p N : ℕ) : Prop where
  high : 256 < p
  bound : p + N*N ≤ W.hi

theorem Region.room (l : Region W p N) : 256 < W.hi :=
  l.high.trans_le ((Nat.le_add_right ..).trans l.bound)

theorem Region.count (l : Region W p N) : N*N ≤ W.hi :=
  (Nat.le_add_left ..).trans l.bound

theorem Region.side (l : Region W p N) : N ≤ W.hi :=
  (Nat.le_mul_self N).trans l.count

theorem Region.slot (l : Region W p N) (k : Fin (N*N)) :
    256 < p+k.val ∧ p+k.val < W.hi :=
  ⟨l.high.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left k.isLt p).trans_le l.bound⟩

structure Source (p : ℕ) (A : HighBits.Edge N) (m : Memory) : Prop where
  dim : m 210 = (N : ℤ)
  ptr : m 30 = (p : ℤ)
  table : Edge.TableAt m p A

def readOps : Ops :=
  [.const r[21] 1, .sub r[20] r[20] r[21], .add r[22] r[30] r[20], .load r[23] r[22]]

def scanInit : Ops := [.load r[34] r[30], .mul r[20] r[210] r[210]]
def scanBody : Text := .seq (block readOps) (minText r[34] r[23])
def scanText : Text := .seq (block scanInit) (.whilePos r[20] scanBody)

def scanWrites : Finset ℕ := insert 34 Edge.controlWrites

theorem mem_scanWrites {a : ℕ} :
    a ∈ scanWrites ↔ a = 34 ∨ (20 ≤ a ∧ a < 30) ∨ a = 256 := by
  rw [scanWrites, Finset.mem_insert, Edge.mem_controlWrites]

theorem Source.keep (h : Source p A m) (l : Region W p N)
    (fr : SameOutside scanWrites m u) : Source p A u := by
  refine ⟨(fr 210 (by rw [mem_scanWrites]; omega)).trans h.dim,
    (fr 30 (by rw [mem_scanWrites]; omega)).trans h.ptr, ?_⟩
  rw [Edge.tableAt_iff_flat]
  intro k
  have lo := (l.slot k).1
  exact (fr _ (by rw [mem_scanWrites]; omega)).trans (Edge.tableAt_iff_flat.mp h.table k)

/-- Both passes use exactly this predecrement and indirect read. -/
theorem read_run (k : Fin (N*N)) (l : Region W p N)
    (src : Source p A m) (c : m 20 = ((k.val+1 : ℕ) : ℤ))
    (fits : Edge.FitsTable w A) (wide : w ≤ (W.env 0).width) :
    Checked W (block readOps) m 4 Edge.controlWrites
      (fun u => u 20 = (k.val : ℤ) ∧ u 23 = A k.divNat k.modNat) := by
  have room := l.room
  obtain ⟨lo, hi⟩ := l.slot k
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : addressBits k.val ≤ (W.env 0).width := address_word (i := k.val) (by omega)
  have wc : bits ((k.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have addr : bits ((p : ℤ) + k.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((p : ℤ) + k.val).toNat = p + k.val := by omega
  have e20 : p+k.val ≠ 20 := by omega
  have e21 : p+k.val ≠ 21 := by omega
  have e22 : p+k.val ≠ 22 := by omega
  have cell := Edge.tableAt_iff_flat.mp src.table k
  have wc' := (fits k.divNat k.modNat).trans wide
  refine Checked.block readOps ?_ ?_ ?_
  · simp [readOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, c, src.ptr, eff, e20, e21, e22, cell,
      wp, one, wk, wc, addr, wc']
    omega
  · simp [readOps, writesIn, Named.Op.lower, Op.writeAddress, Edge.mem_controlWrites]
  · simp [readOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c, src.ptr,
      eff, e20, e21, e22, cell]

private theorem init_run (pos : 0 < N) (l : Region W p N)
    (src : Source p A m) (fits : Edge.FitsTable w A) (wide : w ≤ (W.env 0).width) :
    Checked W (block scanInit) m 2 scanWrites
      (fun u => u 20 = ((N*N : ℕ) : ℤ) ∧ u 34 = A ⟨0,pos⟩ ⟨0,pos⟩) := by
  have room := l.room
  have hi : p < W.hi := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos pos pos)) l.bound
  have wp : addressBits p ≤ (W.env 0).width := address_word hi.le
  have wn : addressBits N ≤ (W.env 0).width := address_word l.side
  have cell : m p = A ⟨0,pos⟩ ⟨0,pos⟩ := by simpa using src.table ⟨0,pos⟩ ⟨0,pos⟩
  have wx := (fits ⟨0,pos⟩ ⟨0,pos⟩).trans wide
  refine Checked.block scanInit ?_ ?_ ?_
  · simp [scanInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, src.dim, src.ptr, cell, wp, wn, wx]
    omega
  · simp [scanInit, writesIn, Named.Op.lower, Op.writeAddress, mem_scanWrites]
  · simp [scanInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      src.dim, src.ptr, cell]

/-- The candidate is attained, and it is below the entire processed suffix. -/
structure Scanned (p : ℕ) (A : HighBits.Edge N) (j : ℕ) (m : Memory) : Prop where
  src : Source p A m
  count : m 20 = (j : ℤ)
  witness : ∃ i r, A i r = m 34
  least : ∀ k : Fin (N*N), j ≤ k.val → m 34 ≤ A k.divNat k.modNat

private theorem scan_round (k : Fin (N*N)) (l : Region W p N)
    (fits : Edge.FitsTable w A) (wide : w + 1 ≤ (W.env 0).width)
    (h : Scanned p A (k.val+1) m) :
    Checked W scanBody m (4+9) scanWrites (Scanned p A k.val) := by
  have read := read_run k l h.src h.count fits (by omega)
  obtain ⟨i,r,eq⟩ := h.witness
  have wx : bits (m 34) ≤ w := eq ▸ fits i r
  have mid : Checked W (block readOps) m 4 scanWrites
      (fun u => u 20 = (k.val : ℤ) ∧ u 23 = A k.divNat k.modNat ∧ u 34 = m 34) :=
    read.mono (Finset.subset_insert ..) le_rfl fun _ fr v =>
      ⟨v.1, v.2, fr 34 (by rw [Edge.mem_controlWrites]; omega)⟩
  refine mid.seq_same ?_
  rintro s fr ⟨c,v,a⟩
  have cmp := min_run (a := r[34]) (b := r[23]) l.room (by decide) a v wx (fits _ _) wide
  have sub : cmpWrites r[34] ⊆ scanWrites := by
    intro x hx
    simp only [cmpWrites, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_scanWrites]
    omega
  apply cmp.mono sub le_rfl
  intro u keep out
  change u 34 = min (m 34) (A k.divNat k.modNat) at out
  refine ⟨h.src.keep l (fr.trans (frame_mono keep sub)),
    (keep 20 (by decide)).trans c, ?_, ?_⟩
  · rw [out]
    rcases min_choice (m 34) (A k.divNat k.modNat) with e|e
    · exact ⟨i,r,eq.trans e.symm⟩
    · exact ⟨_,_,e.symm⟩
  · intro f hf
    rw [out]
    rcases hf.eq_or_lt with e|e
    · rw [Fin.ext e]
      exact min_le_right _ _
    · exact (min_le_left ..).trans (h.least f e)

def scanTicks (N : ℕ) : ℕ := 2 + (N*N * (4+9+3) + 3)

theorem scan_run (pos : 0 < N) (l : Region W p N) (src : Source p A m)
    (fits : Edge.FitsTable w A) (wide : w + 1 ≤ (W.env 0).width) :
    Checked W scanText m (scanTicks N) scanWrites (fun u => u 34 = edgeMin A) := by
  refine (init_run pos l src fits (by omega)).seq_same ?_
  rintro s fr ⟨count, value⟩
  have start : Scanned p A (N*N) s :=
    ⟨src.keep l fr, count, ⟨_,_,value.symm⟩, fun k hk => False.elim (k.isLt.not_ge hk)⟩
  have loop : Checked W (.whilePos r[20] scanBody) s (N*N * (4+9+3) + 3) scanWrites
      (Scanned p A 0) := by
    apply Checked.countdown (I := Scanned p A) l.room (by decide) l.count start
    · exact fun _ _ h => h.count
    · intro j t h
      have c := (SameOutside.refl scanWrites t).update (show ctl ∈ scanWrites by decide) (1 : ℤ)
      refine ⟨h.src.keep l c, ?_, ?_, ?_⟩
      · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.count
      · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.witness
      · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.least
    · exact fun j t hj h => scan_round ⟨j,hj⟩ l fits wide h
  apply loop.result
  intro u _ h
  obtain ⟨i,j,eq⟩ := h.witness
  obtain ⟨a,b,att⟩ := min_attained pos A
  have least := (flat_iff (f := A) (P := fun z => u 34 ≤ z)).mp
    (fun k => h.least k (Nat.zero_le _))
  exact le_antisymm ((least a b).trans_eq att) ((edgeMin_le A i j).trans_eq eq)

#print axioms scanText
#print axioms scan_run

end CVPRelease.ShiftBlock
