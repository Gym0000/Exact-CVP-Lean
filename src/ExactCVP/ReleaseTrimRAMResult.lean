import ExactCVP.ReleaseTrimRAMCopy

/-! Read back the two dense arrays using the returned count. Neither
reader takes a survivor count or an ID list from the caller. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

open Spec (Coeff Basis)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

def readIDs (s : Memory) : List ℕ :=
  List.ofFn fun i : Fin (s 41).toNat => (s ((s 217).toNat+i.val)).toNat

def readRows (n : ℕ) (s : Memory) : List (Coeff n) :=
  List.ofFn fun i : Fin (s 41).toNat => fun j => s ((s 218).toNat+i.val*n+j.val)

theorem Indexed.read (h : Indexed c f s) : readIDs s = (selected c f).map Fin.val := by
  unfold readIDs
  simp only [h.count, h.ready.input.ids, Int.toNat_natCast]
  have vals : (fun i : Fin (selected c f).length => (s (c.ids+i.val)).toNat) =
      Fin.val ∘ (selected c f).get := by
    funext i
    rw [h.ids _ i.isLt, Int.toNat_natCast]
    rfl
  change (List.ofFn fun i : Fin (selected c f).length => (s (c.ids+i.val)).toNat) = _
  rw [vals, ← List.map_ofFn, List.ofFn_get]

theorem rows_read (h : Rows src dst Z s) (count : s 41 = (is.length : ℤ))
    (out : TableAt s dst (fun i => Z (is.get i))) :
    readRows n s = is.map Z := by
  unfold readRows
  simp only [count, h.dest, Int.toNat_natCast]
  have vals : (fun i : Fin is.length => fun j : Fin n => s (dst+i.val*n+j.val)) =
      Z ∘ is.get := funext fun i => funext (out i)
  change (List.ofFn fun i : Fin is.length => fun j : Fin n => s (dst+i.val*n+j.val)) = _
  rw [vals, ← List.map_ofFn, List.ofFn_get]

theorem table_of_read {xs : List (Coeff n)} (dest : s 218 = (dst : ℤ))
    (eq : readRows n s = xs) : TableAt s dst xs.get := by
  subst xs
  intro i j
  rw [List.get_eq_getElem]
  unfold readRows at i ⊢
  rw [List.getElem_ofFn]
  simp [dest]

def ticks (c : Params) (f : Fin u → ℤ) (n : ℕ) :=
  filterTicks c f + gatherTicks (selected c f).length n

def footprint (c : Params) (f : Fin u → ℤ) (dst n : ℕ) :=
  writes c dst u ((selected c f).length*n)

structure Output (c : Params) (src dst : ℕ) (f : Fin u → ℤ) (Z : IntTable u n) (s : Memory) : Prop where
  index : Indexed c f s
  input : Rows src dst Z s
  data : TableAt s dst (fun i => Z ((selected c f).get i))
  ids : readIDs s = (selected c f).map Fin.val
  rows : readRows n s = (selected c f).map Z
  order : (readIDs s).Pairwise (· < ·)

/-- Exact end-to-end execution, with a write prefix restricted to the
checked output size even if the unchecked prefix overflows. -/
theorem trim_exact (l : TableLayout W c src dst u n w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) (values : FitsTable w Z) :
    ∃ y, ExactRun W trimText s y (ticks c f n) (footprint c f dst n) ∧ Output c src dst f Z y := by
  obtain ⟨m, filter, indexed⟩ := index_exact l.toLayout h fit
  have mid := rows.keep_index l filter.frame
  have copy : CopyInput c src dst Z (selected c f) m :=
    ⟨mid, selected_le .., indexed.ids, indexed.ready.one, indexed.count, indexed.ready.input.ids⟩
  obtain ⟨y, gather, data, control⟩ := gather_exact l values copy
  have fr := gather.frame.mono (gather_mono (Nat.mul_le_mul_right n copy.le))
  have done := indexed.keep_copy l fr control
  have orig := mid.keep_copy l fr
  refine ⟨y, (filter.enlarge Finset.subset_union_left).seq (gather.enlarge Finset.subset_union_right),
    done, orig, data, done.read, rows_read orig done.count data, ?_⟩
  rw [done.read, List.pairwise_map]
  exact chronological c f

theorem trim_run (l : TableLayout W c src dst u n w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) (values : FitsTable w Z) :
    Runs W trimText s (ticks c f n) (footprint c f dst n) (Output c src dst f Z) := by
  obtain ⟨_, path, result⟩ := trim_exact l h fit rows values
  exact path.runs result

variable {p : ℕ} {A : Basis p n} {t : Fin p → ℚ} {margin : ℚ}
  {xs : List (Coeff n)} {g : Fin xs.length → ℤ}

/-- The high-level postcondition gives the dense table, its exact length,
and the ordered occurrence IDs. It also retains both original input arrays. -/
structure Result (c : Params) (src dst : ℕ) (A : Basis p n) (t : Fin p → ℚ) (margin : ℚ)
    (xs : List (Coeff n)) (g : Fin xs.length → ℤ) (s : Memory) : Prop where
  physical : Output c src dst g xs.get s
  read : readRows n s = CleanList.checked c.a c.d (CleanList.trim A t margin xs)
  length : s 41 = ((CleanList.checked c.a c.d (CleanList.trim A t margin xs)).length : ℤ)
  dense : TableAt s dst (CleanList.checked c.a c.d (CleanList.trim A t margin xs)).get

theorem Output.result (out : Output c src dst g xs.get s)
    (rep : Represents c A t margin xs g) : Result c src dst A t margin xs g s := by
  have eq := out.rows.trans rep.checked_eq
  refine ⟨out, eq, ?_, table_of_read out.input.dest eq⟩
  rw [← rep.checked_eq, List.length_map, out.index.count]

theorem trim_contract (l : TableLayout W c src dst xs.length n w) (h : Input c g s)
    (fit : Bounds c g w) (rows : Rows src dst xs.get s) (values : FitsTable w xs.get)
    (rep : Represents c A t margin xs g) :
    Runs W trimText s (ticks c g n) (footprint c g dst n) (fun y =>
      Result c src dst A t margin xs g y ∧ SameOutside (footprint c g dst n) s y) ∧
    PrefixIn trimText s (ticks c g n) (footprint c g dst n) := by
  obtain ⟨_, path, result⟩ := trim_exact l h fit rows values
  exact ⟨path.runs ⟨result.result rep, path.frame⟩, path.writes⟩

#print axioms trim_contract
#print axioms trim_run
end CVPRelease.TrimRAM
