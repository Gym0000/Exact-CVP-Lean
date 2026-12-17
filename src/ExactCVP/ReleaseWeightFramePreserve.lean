import ExactCVP.ReleaseWeightFrameCost

/-! # Recovery of the caller's live state, including the old high frame -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

/-- All high words outside the allocation are preserved, even on dirty
memory. The low exclusions also protect the three still unprepared ports. -/
structure Frame (f m l k N : ℕ) (v u : Memory) : Prop where
  frame : SameOutside (writes f m l k N) v u
  prior : ∀ i, 256 < i → i < f → u i = v i
  tail : ∀ i, frontier f m l k N ≤ i → u i = v i
  caller : ∀ i, (140 ≤ i ∧ i < 150) ∨ i = 155 ∨ (157 ≤ i ∧ i < 200) → u i = v i
  raw : u 56 = v 56 ∧ u 57 = v 57
  stable : ∀ i, 240 ≤ i → i < 256 → u i = v i

theorem frame_of (hf : 257 < f) (fr : SameOutside (writes f m l k N) v u) :
    Frame f m l k N v u := by
  have high : f ≤ frontier f m l k N := Nat.le_add_right ..
  refine ⟨fr,fun i lo hi => fr i ?_,fun i hi => fr i ?_,fun i hi => fr i ?_,
    ⟨fr 56 ?_,fr 57 ?_⟩,fun i lo hi => fr i ?_⟩
  all_goals rw [mem_writes]; omega

namespace Frame

variable (h : Frame f m l k N v u)
include h

theorem high (i : ℕ) (lo : 265 ≤ i) (hi : i < f) : u i = v i := h.prior i (by omega) hi

theorem clean (old : Guest.Clean f v) : Guest.Clean (frontier f m l k N) u := by
  intro i hi
  exact (h.tail i hi).trans (old i ((Nat.le_add_right ..).trans hi))

theorem words {p : ℕ} {ws : List ℤ} (lo : 256 < p) (hi : p + ws.length ≤ f)
    (atEntry : WordsAt v p ws) : WordsAt u p ws :=
  fun i => (h.prior _ (by omega) (by omega)).trans (atEntry i)

/-- The plan can occupy any previous high range, including one adjacent to f. -/
theorem spine {d r : ℕ} {p : PickScan.Fraction} {fs : List (Spine.Frame r)}
    (lo : 256 < d) (hi : SpineRAM.top d fs.length ≤ f)
    (atEntry : SpineRAM.Stored v d p fs) : SpineRAM.Stored u d p fs := by
  intro i lt
  apply h.words _ _ (atEntry i lt)
  · unfold SpineRAM.top; omega
  · rw [SpineRAM.record_length]
    unfold SpineRAM.top at hi ⊢
    omega

theorem cache {p r : ℕ} {C : LevelReuse.Cache r} (lo : 256 < p)
    (hi : p + CacheRAM.cells r ≤ f) (atEntry : CacheRAM.Materialized p C v) :
    CacheRAM.Materialized p C u :=
  SpineRAM.cache_keep atEntry (fun i left right => h.prior i (by omega) (by omega))

theorem sources (layout : Layout a c f m l k xs.length)
    (input : Input a c f X y D k xs n v) : GramRAM.Packed u a X y ∧ Edge.TableAt u c xs.get := by
  have ha := layout.colsHigh
  have hc := layout.childHigh
  have hx := layout.colsEnd
  have hz := layout.childEnd
  constructor
  · intro j hj i
    have := Nat.mul_le_mul_right m hj
    rw [Nat.succ_mul] at hx
    exact (h.prior _ (by omega) (by omega)).trans (input.cut.xs j hj i)
  · intro i j
    have := Edge.flat_bound i j
    exact (h.prior _ (by omega) (by omega)).trans (input.children i j)

end Frame

theorem Ports.readback (p : Ports f m l k N n u) :
    WordsAt u 150 [N,sumBase f m l k N,records f m l k N,l,n] ∧
    u 156 = ↑k ∧ (u 113).toNat = (u 151).toNat + (u 150).toNat ∧
    (u 152).toNat + (u 150).toNat * ((u 153).toNat - (u 156).toNat) +
      4*(u 150).toNat = (u 151).toNat ∧
    (u 113).toNat = f + allocation m l k N ∧ (u 150 = 0 ↔ N = 0) := by
  obtain ⟨_,_,endp,sep⟩ := capacity f m l k N
  refine ⟨?_,p.cut,?_,?_,?_,?_⟩
  · simp [wordsAt_cons, p.count, p.cumulative, p.table, p.rank, p.original]
  · rw [p.free,p.cumulative,p.count,Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast,endp]
  · simp only [p.table,p.count,p.rank,p.cut,p.cumulative,Int.toNat_natCast]
    exact sep
  · rw [p.free,Int.toNat_natCast]; rfl
  · rw [p.count,Int.natCast_eq_zero]

theorem Ports.tail (p : Ports f m l k N n u) (fr : Frame f m l k N v u)
    (old : Guest.Clean f v) : Guest.Clean (u 113).toNat u := by
  rw [p.free, Int.toNat_natCast]
  exact fr.clean old

/-- Any further code writing only outside the seven ports inherits the ABI. -/
theorem Ports.retain {E : Finset ℕ} (p : Ports f m l k N n v)
    (fr : SameOutside E v u) (keep : Disjoint E (saveWrites ∪ portWrites)) :
    Ports f m l k N n u := by
  have eq (i : ℕ) (hi : i ∈ saveWrites ∪ portWrites) : u i = v i :=
    fr _ (Finset.disjoint_right.mp keep hi)
  exact ⟨(eq 150 (by decide)).trans p.count, (eq 151 (by decide)).trans p.cumulative,
    (eq 152 (by decide)).trans p.table, (eq 153 (by decide)).trans p.rank,
    (eq 154 (by decide)).trans p.original, (eq 156 (by decide)).trans p.cut,
    (eq 113 (by decide)).trans p.free⟩

#print axioms frame_of
#print axioms Frame.spine
#print axioms Frame.cache
#print axioms Frame.sources
#print axioms Ports.readback
#print axioms Ports.tail
#print axioms Ports.retain

end CVPRelease.WeightFrame
