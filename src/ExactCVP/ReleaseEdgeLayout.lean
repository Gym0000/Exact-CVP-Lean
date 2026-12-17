import ExactCVP.ReleaseEdgeScalar

/-!
# Resident tables and their memory frame

Only the output must be disjoint from the two inputs. In particular coincident
inputs, adjacent intervals and empty buffers are permitted.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

variable {W : Window} {m u : Memory} {p q out T d w : ℕ} {X Y : IntTable T d}

/-- Contiguous rows with the dimension as stride. -/
def TableAt (m : Memory) (p : ℕ) (X : IntTable T d) : Prop :=
  ∀ i, RowAt m (p + i.val*d) (X i)

def FitsTable (w : ℕ) (X : IntTable T d) : Prop := ∀ i, Fits w (X i)

/-- The rectangular index used by the memory layout, including the square
output case. -/
theorem flat_index (k : Fin (T*d)) :
    k.divNat.val * d + k.modNat.val = k.val := by
  change k.val / d * d + k.val % d = k.val
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem flat_bound (i : Fin T) (r : Fin d) : i.val*d + r.val < T*d := by
  have h := Nat.mul_le_mul_right d i.isLt
  rw [Nat.succ_mul] at h
  omega

theorem row_end (i : Fin T) (d : ℕ) : i.val*d + d ≤ T*d := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right d i.isLt

theorem tableAt_iff_flat :
    TableAt m p X ↔ RowAt m p (fun k : Fin (T*d) => X k.divNat k.modNat) := by
  constructor
  · intro table k
    have cell := table k.divNat k.modNat
    rw [Nat.add_assoc, flat_index] at cell
    exact cell
  · intro table i r
    let k : Fin (T*d) := finProdFinEquiv (i, r)
    have id : (k.divNat, k.modNat) = (i, r) := finProdFinEquiv.symm_apply_apply (i, r)
    have ix : k.divNat = i := congrArg Prod.fst id
    have rx : k.modNat = r := congrArg Prod.snd id
    have idx := flat_index k
    rw [ix, rx] at idx
    rw [Nat.add_assoc, idx, table k]
    exact congrArg₂ X ix rx

/-- The target has the same `IntTable` representation as the inputs. -/
def scores (X Y : IntTable T d) : IntTable T T :=
  fun i j => Split.intEdge (X i) (Y j)

theorem scores_fit (hx : FitsTable w X) (hy : FitsTable w Y) :
    FitsTable (accWidth w d) (scores X Y) :=
  fun i j => score_bits (hx i) (hy j)

structure TileLayout (W : Window) (p q out T d : ℕ) : Prop where
  pHigh : 256 < p
  qHigh : 256 < q
  outHigh : 256 < out
  pEnd : p + T*d ≤ W.hi
  qEnd : q + T*d ≤ W.hi
  outEnd : out + T*T ≤ W.hi
  pFree : Disjoint (rg p (T*d)) (rg out (T*T))
  qFree : Disjoint (rg q (T*d)) (rg out (T*T))

namespace TileLayout

theorem ofApart (ph : 256 < p) (qh : 256 < q) (oh : 256 < out)
    (pe : p + T*d ≤ W.hi) (qe : q + T*d ≤ W.hi) (oe : out + T*T ≤ W.hi)
    (po : apart p (T*d) out (T*T)) (qo : apart q (T*d) out (T*T)) :
    TileLayout W p q out T d :=
  ⟨ph, qh, oh, pe, qe, oe, apart_disjoint po, apart_disjoint qo⟩

variable (lay : TileLayout W p q out T d)
include lay

theorem room : 256 < W.hi := lay.outHigh.trans_le ((Nat.le_add_right ..).trans lay.outEnd)

theorem count_bound : T*T ≤ W.hi := (Nat.le_add_left ..).trans lay.outEnd

theorem side_bound : T ≤ W.hi :=
  (Nat.le_mul_self T).trans lay.count_bound

theorem rows (i j : Fin T) : RowLayout W (p + i.val*d) (q + j.val*d) d := by
  refine ⟨lay.pHigh.trans_le (Nat.le_add_right ..), lay.qHigh.trans_le (Nat.le_add_right ..),
    ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (row_end i d) _).trans lay.pEnd
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (row_end j d) _).trans lay.qEnd

theorem slot (k : Fin (T*T)) : 256 < out + k.val ∧ out + k.val < W.hi :=
  ⟨lay.outHigh.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left k.isLt _).trans_le lay.outEnd⟩

theorem reg_free {a : ℕ} (lo : 200 ≤ a) (hi : a < 205) : a ∉ tileWrites out T := by
  have h := lay.outHigh
  rw [mem_tileWrites]
  omega

end TileLayout

/-- No entry value is prescribed for 20–29, 256, or any output cell. -/
structure TileArgs (p q out T d : ℕ) (m : Memory) : Prop where
  left : m 200 = (p : ℤ)
  right : m 201 = (q : ℤ)
  dim : m 202 = (d : ℤ)
  side : m 203 = (T : ℤ)
  dest : m 204 = (out : ℤ)

structure TileInput (p q out : ℕ) (X Y : IntTable T d) (m : Memory) : Prop where
  args : TileArgs p q out T d m
  xs : TableAt m p X
  ys : TableAt m q Y

theorem TableAt.keep (h : TableAt m p X) (high : 256 < p)
    (sep : Disjoint (rg p (T*d)) (rg out (T*T))) (fr : SameOutside (tileWrites out T) m u) :
    TableAt u p X := by
  rw [tableAt_iff_flat] at h ⊢
  intro k
  have mem : p + k.val ∈ rg p (T*d) := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
  have away := Finset.disjoint_left.mp sep mem
  have free : p + k.val ∉ tileWrites out T := by
    rw [tileWrites, Finset.mem_union, mem_controlWrites]
    rintro (bad | bad)
    · omega
    · exact away bad
  exact (fr _ free).trans (h k)

theorem TileInput.keep (h : TileInput p q out X Y m) (lay : TileLayout W p q out T d)
    (fr : SameOutside (tileWrites out T) m u) : TileInput p q out X Y u := by
  refine ⟨?_, h.xs.keep lay.pHigh lay.pFree fr, h.ys.keep lay.qHigh lay.qFree fr⟩
  exact ⟨(fr 200 (lay.reg_free (by decide) (by decide))).trans h.args.left,
    (fr 201 (lay.reg_free (by decide) (by decide))).trans h.args.right,
    (fr 202 (lay.reg_free (by decide) (by decide))).trans h.args.dim,
    (fr 203 (lay.reg_free (by decide) (by decide))).trans h.args.side,
    (fr 204 (lay.reg_free (by decide) (by decide))).trans h.args.dest⟩

/-- Exactly one possible high write during one pass through the outer body. -/
def cellWrites (a : ℕ) : Finset ℕ := insert a controlWrites

theorem cell_subset (out : ℕ) (k : Fin (T*T)) :
    cellWrites (out + k.val) ⊆ tileWrites out T := by
  apply Finset.insert_subset
  · exact Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  · exact Finset.subset_union_left

theorem edge_subset : edgeWrites ⊆ controlWrites := by
  intro a ha
  rw [mem_edgeWrites] at ha
  rw [mem_controlWrites]
  omega

#print axioms scores
#print axioms tableAt_iff_flat
#print axioms TileInput.keep

end CVPRelease.Edge
