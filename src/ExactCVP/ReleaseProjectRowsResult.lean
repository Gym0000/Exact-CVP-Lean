import ExactCVP.ReleaseProjectRowsPlaced

/-! # From the returned signed words to the rational projected query -/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open GramRebase (projected scale)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

variable {a : Bases} {c : Schedule} {L m n k w : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {u v : Memory} {W : Window}

variable {A : Spec.Basis m n} {t : Fin m → ℚ}
    {P : Program} {s z : State} {hn : n ≤ m}

/-- Read through the returned base and row stride. The type indices only
restrict the observation to the physical rectangle. -/
def readRows (v : Memory) (m r : ℕ) : Split.IntTable m r :=
  fun i j => v ((v 232).toNat + i.val * (v 231).toNat + j.val)

theorem Output.read (out : Output a X y D k v) :
    readRows v m (n-k) = projected X y k := by
  funext i j
  rw [readRows, out.base, out.cols, Int.toNat_natCast, Int.toNat_natCast]
  exact out.table i j

theorem Output.product (out : Output a X y D k v) :
    v 235 = D * (GramCore.run X y k).denom := by
  rw [out.denom, scale, mul_comm]

/-- The vector copied after the last row consumes exactly r additional
words. The first free word covers the old cut output as well. -/
theorem Output.addresses (out : Output a X y D k v) (lay : Layout L m n a) (hk : k < n) :
    257 < (v 232).toNat ∧
    (v 232).toNat = a.free + n*m + (n-k) ∧
    (v 239).toNat = (v 232).toNat + m*(n-k) + (n-k) ∧
    a.free + (n+1)*m ≤ (v 239).toNat := by
  rw [out.base, out.next, Int.toNat_natCast, Int.toNat_natCast]
  refine ⟨?_, q_eq a m hk.le, ?_, cut_end a m hk⟩
  · rw [q_eq a m hk.le]
    have := free_high lay
    omega
  · rw [frontier, words, Nat.mul_comm m, Nat.add_assoc]

/-- The extra w bits in the Gram field pay for the multiplication by D. -/
theorem output_bits (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w) (k : ℕ) :
    bits (scale X y D k) ≤ GramActual.field m n w ∧
    Edge.FitsTable (GramInteger.storeBits m n w) (projected X y k) := by
  have mag := GramInteger.run_bounded (B := w) ind small.1 small.2 k
  refine ⟨?_, fun i j => mag.cols (Pick.offset k j) i⟩
  rw [GramActual.field_eq, scale, mul_comm]
  exact (LinftySVP.Algorithm.bits_mul_bound ..).trans (Nat.add_le_add denBits mag.denom)

/-- A consumer may read the signed rows using just the returned registers.
No right matrix, encoded query or guest invocation is part of this result. -/
structure Result (c : Schedule) (L : ℕ) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (k w : ℕ) (A : Spec.Basis m n) (u : Memory) : Prop
    extends Output a X y D k u where
  header : Header c L m n D a k u
  original : GramRAM.Packed u a.cols X y
  clean : Guest.Clean (frontier a m n k) u
  positive : 0 < scale X y D k
  scaleBits : bits (scale X y D k) ≤ GramActual.field m n w
  rowBits : Edge.FitsTable (GramInteger.storeBits m n w) (projected X y k)
  represents : QueryRAM.Represents (projected X y k) (scale X y D k) (Projector.image A k)
  cleared : ShortestRAM.Cleared (Projector.image A k) (projected X y k) (scale X y D k : ℚ)
  full : LinearIndependent ℚ (Projector.image A k).col

theorem result_of_frame (out : Output a X y D k u) (fr : Preserved a m n k v u)
    (header : Header c L m n D a k v) (lay : Layout L m n a)
    (data : GramRAM.Packed v a.cols X y) (unused : Guest.Clean a.free v)
    (hk : k ≤ n) (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w) :
    Result c L a X y D k w A u := by
  obtain ⟨pos, query, _⟩ := rep.at_cut full hk
  obtain ⟨den, rows⟩ := output_bits (rep.independent full) small denBits k
  exact ⟨out, fr.header header, fr.packed lay data, fr.clean unused, pos, den, rows,
    query, rep.selection full hk, Projector.image_independent A full k⟩

theorem Result.readback (h : Result c L a X y D k w A u) :
    0 < u 235 ∧ Guest.Clean (u 239).toNat u ∧
    QueryRAM.Represents (readRows u m (n-k)) (u 235) (Projector.image A k) ∧
    ShortestRAM.Cleared (Projector.image A k) (readRows u m (n-k)) (u 235 : ℚ) := by
  rw [h.toOutput.read, h.denom, h.next, Int.toNat_natCast]
  exact ⟨h.positive, h.clean, h.represents, h.cleared⟩

theorem Result.word (h : Result c L a X y D k w A u) (i : Fin m) (j : Fin (n-k)) :
    (u ((u 232).toNat + i.val * (u 231).toNat + j.val) : ℚ) =
      (u 235 : ℚ) * Projector.image A k i j :=
  h.readback.2.2.1 i j

/-- Exact length, composable postcondition and prefix writes from just
the resident input. The continuation may choose its own placement. -/
theorem certified (header : Header c L m n D a k v) (lay : Layout L m n a)
    (data : GramRAM.Packed v a.cols X y) (unused : Guest.Clean a.free v)
    (hk : k < n) (hn : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (denBits : bits D ≤ w) :
    Runs (window a m n k w) projectText v (ticks m n k) (writes a m n k)
      (Result c L a X y D k w A) ∧
    PrefixIn projectText v (ticks m n k) (writes a m n k) := by
  obtain ⟨_, path, out⟩ := exact_run header lay data hk hn (rep.independent full) small denBits
  exact ⟨path.runs (result_of_frame out (preserved lay hk path.frame) header lay data unused
    hk.le rep full small denBits), path.writes⟩

/-- The caller and the library certificate share the same return memory. -/
theorem placed (header : Header c L m n D a k s.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed s.mem a.cols X y) (unused : Guest.Clean a.free s.mem)
    (hk : k < n) (hn : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (denBits : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ z, Execution P s z a X y D k w hn ∧
      Runs (window a m n k w) projectText s.mem (ticks m n k) (writes a m n k)
        (fun u => u = z.mem ∧ Result c L a X y D k w A u) ∧
      PrefixIn projectText s.mem (ticks m n k) (writes a m n k) ∧
      run P (ticks m n k) s = PMF.pure z ∧ z.pc = s.pc+132 ∧ z.halted = false ∧
      SameOutside (writes a m n k) s.mem z.mem ∧ Preserved a m n k s.mem z.mem ∧
      Result c L a X y D k w A z.mem ∧
      z.time ≤ s.time + fee a m n k w s.pc ∧
      QueryRAM.Represents (readRows z.mem m (n-k)) (z.mem 235) (Projector.image A k) ∧
      ShortestRAM.Cleared (Projector.image A k) (readRows z.mem m (n-k)) (z.mem 235 : ℚ) := by
  obtain ⟨z, h⟩ := physical header lay data hk hn (rep.independent full) small denBits live here
  have fr := preserved lay hk h.frame
  have res := result_of_frame h.result fr header lay data unused hk.le rep full small denBits
  exact ⟨z, h, h.path.runs ⟨rfl, res⟩, h.path.writes, h.law, h.pc, h.live, h.frame, fr, res,
    h.time, res.readback.2.2⟩

#print axioms readRows
#print axioms Output.product
#print axioms Output.addresses
#print axioms output_bits
#print axioms Result.readback
#print axioms Result.word
#print axioms certified
#print axioms placed
end CVPRelease.ProjectRows
