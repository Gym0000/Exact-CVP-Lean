import ExactCVP.ReleaseColdCacheScan
import ExactCVP.ReleaseColdCacheOnce

/-! # Exact signed loads and stores of the canonical packing prefix -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

open Edge (Observed Log)
open WarmClear (MoveSpace Source)
open ColumnRAM (descending descending_count)
variable {f m n p q i w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s u v : Memory}
variable {W : Window} {P : Program} {z : State}

/-- At flat index j*m+i the read uses i*n+j and the write uses j*m+i. -/
def transposed (B : Basis m n) (t : Fin m → ℚ) (i : Fin (n*m)) : ℤ :=
  columns B t i.divNat i.modNat

def packLog (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) : Log :=
  List.replicate 8 none ++ (scanLog f p m n (transposed B t) ++
    scanLog (f+n*m) q 1 1 (rhs B t))

def prepareLog (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) : Log :=
  packLog p q f B t ++ List.replicate 10 none

theorem packLog_length (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) :
    (packLog p q f B t).length = packTicks m n := by
  rw [packLog, List.length_append, List.length_append, scan_length, scan_length]
  rfl

theorem prepareLog_length (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) :
    (prepareLog p q f B t).length = packTicks m n + 10 := by
  rw [prepareLog, List.length_append, packLog_length, List.length_replicate]

theorem matrix_log (lp : 257 < p) (sep : p+m*n ≤ f) (hi : f+n*m ≤ W.hi)
    (hm : m ≤ W.hi) (hn : n ≤ W.hi) (regs : Opened p q f m n s)
    (mat : TableAt s p (fun i j => columns B t j i))
    (small : GramRAM.Small (W.env 0).width (columns B t) (rhs B t)) :
    Observed WarmClear.transpose s (scanLog f p m n (transposed B t)) := by
  have room : MoveSpace W f p (n*m) m n 0 :=
    ⟨lp, by omega, hi, hm, hn, Nat.zero_le _, fun i =>
      (Nat.add_lt_add_left (Edge.flat_bound i.modNat i.divNat) p).trans_le sep⟩
  have cell (i : Fin (n*m)) : s (p + WarmClear.offset m n i.val) = transposed B t i := by
    rw [WarmClear.offset, ← Nat.add_assoc]
    exact mat i.modNat i.divNat
  have fit (i : Fin (n*m)) : bits (transposed B t i) ≤ (W.env 0).width :=
    small.1 i.divNat i.modNat
  have source : Source W p m n 0 (transposed B t) s :=
    ⟨fun i => by rw [cell, sub_zero], fun i => by rw [cell]; exact fit i, fit⟩
  exact scan_observed room source
    (WarmClear.transpose_setup lp sep (by omega) hm hn regs.matrix regs.count
      regs.rows regs.cols regs.next)
    (Observed.ops _ (by simp [WarmClear.transposeOps, Named.Op.lower]) rfl)

theorem target_log (lq : 257 < q) (sep : q+m ≤ f+n*m) (hi : f+n*m+m ≤ W.hi)
    (ends : s 43 = ((q+m : ℕ) : ℤ)) (rows : s 209 = (m : ℤ))
    (cursor : s 213 = ((f+n*m : ℕ) : ℤ)) (target : RowAt s q (rhs B t))
    (fit : Edge.Fits (W.env 0).width (rhs B t)) :
    Observed (WarmClear.copy r[43] r[209]) s (scanLog (f+n*m) q 1 1 (rhs B t)) := by
  have source : Source W q 1 1 0 (rhs B t) s :=
    ⟨fun i => by rw [WarmClear.offset_one, target i, sub_zero],
      fun i => by rw [WarmClear.offset_one, target i]; exact fit i, fit⟩
  exact scan_observed (WarmClear.linear_space lq sep hi (Nat.zero_le _)) source
    (WarmClear.copy_setup (e := r[43]) (r := r[209]) lq sep (by omega) ends rows (by decide) cursor)
    (Observed.ops _ (by simp [WarmClear.copyOps, Named.Op.lower]) rfl)

theorem pack_observed (h : Input p q f B t s)
    (lay : CacheRAM.Layout W (residual f m n) f (chart f m n) m n)
    (cap : (cvpBits B t).length ≤ (W.env 0).width) :
    Observed pack s (packLog p q f B t) := by
  have lp := h.matrixHigh
  have lq := h.targetHigh
  have hf := h.high
  have stop : f+n*m+m ≤ W.hi := by rw [← residual_eq]; exact lay.qEnd
  have small := (CacheRAM.wire_small B t).widen cap
  obtain ⟨a, first, regs⟩ := open_exact h lay
  have mat : TableAt a p (fun i j => columns B t j i) := by
    rw [← score_columns]
    exact fun i j => (open_high first.frame _ (by omega)).trans (h.matrix i j)
  have head : Observed (block openOps) s (List.replicate 8 none) :=
    Observed.ops _ (by simp [openOps, Named.Op.lower]) rfl
  have read := matrix_log (by omega) h.matrixEnd (by omega) lay.dim lay.count regs mat small
  obtain ⟨b, path, cursor, _⟩ := WarmClear.transpose_exact (W := W) (by omega)
    h.matrixEnd (by omega) lay.dim lay.count regs.matrix regs.count regs.rows regs.cols
    regs.next mat (fun i j => small.1 j i)
  have endp := h.targetEnd
  have tgt : RowAt b q (rhs B t) := by
    rw [← score_rhs]
    exact fun i => (path.frame _ (by rw [WarmClear.mem_scan]; omega)).trans
      ((open_high first.frame _ (by omega)).trans (h.target i))
  have kept := WarmClear.scan_keep path.frame (by omega)
  have copy := target_log (by omega) (by omega) stop
    ((kept 43 (by decide) (by decide) (by decide)).trans regs.last)
    ((kept 209 (by decide) (by decide) (by decide)).trans regs.rows) cursor tgt small.2
  exact head.seq first rfl (read.seq path (scan_length ..) copy)

theorem accesses (h : Input p q f B t z.mem) (live : z.halted = false)
    (here : At P z.pc (program z.pc)) : Chunks.Follows P z (prepareLog p q f B t) := by
  let W := window f m n (cvpBits B t).length
  have lay := layout h.high m n (cvpBits B t).length
  have fit : (cvpBits B t).length ≤ (W.env 0).width := spare ..
  obtain ⟨u, path, _⟩ := pack_exact h lay fit
  have last : Observed (block callOps) u (List.replicate 10 none) :=
    Observed.ops _ (by simp [callOps, Named.Op.lower]) rfl
  exact ((pack_observed h lay fit).seq path (packLog_length ..) last) P z rfl live here.first

/-- There is one store per slot in the packed source, even if a zero is
written into a cell that was already zero. The two passes are disjoint. -/
theorem stores_exact (p q f : ℕ) (B : Basis m n) (t : Fin m → ℚ) (i : ℕ) :
    ((prepareLog p q f B t).filterMap DenomRAM.storeAddress).count i =
      if f ≤ i ∧ i < residual f m n then 1 else 0 := by
  have order : (prepareLog p q f B t).filterMap DenomRAM.storeAddress =
      descending f (n*m) ++ descending (f+n*m) m := by
    simp only [prepareLog, packLog, List.filterMap_append, scan_stores]
    exact List.append_nil _
  rw [order, List.count_append, descending_count, descending_count, residual_eq]
  split_ifs <;> omega

#print axioms prepareLog_length
#print axioms pack_observed
#print axioms accesses
#print axioms stores_exact
end CVPRelease.ColdCache
