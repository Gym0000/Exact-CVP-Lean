import ExactCVP.ReleaseCorrSpaceWords

/-! # Exact sets of indirect reads and stores in the placed program -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Program State Memory run)
open Spec (Basis Coeff)
open Chunks (Access indirect)
open Edge (RowAt Log)
open CorrInit (coordinate transferLog)

variable {m n d j src dst i : ℕ} {a : Access} {x : Fin d → ℤ} {w : ℤ} {u : Memory}
  {p : Plan} {P : Program} {s z : State} {B : Basis m n} {t : Fin m → ℚ}
  {us roots : List (Coeff n)}

/-- An access witnessed at a fetched instruction of a supported prefix. -/
def Occurs (P : Program) (s : State) (k : ℕ) (a : Access) : Prop :=
  ∃ j < k, ∃ v ∈ (run P j s).support, indirect v.mem P[v.pc]? = some a

private theorem loop_mem (hj : j ≤ d) :
    some a ∈ Edge.loopLog (coordinate true src dst x) j hj ↔
    ∃ k : Fin d, k.val < j ∧ (a = .read (src+k.val) (x k) ∨ a = .write (dst+k.val) (x k)) := by
  induction j with
  | zero => simp [Edge.loopLog]
  | succ j ih =>
    rw [Edge.loopLog, List.mem_append, List.mem_append, List.mem_append, ih]
    simp only [coordinate, ite_true, List.mem_cons, List.not_mem_nil, Option.some.injEq,
      reduceCtorEq, or_false, false_or]
    constructor
    · rintro (last | ⟨k, lt, word⟩)
      · exact ⟨⟨j,hj⟩, Nat.lt_succ_self _, last⟩
      · exact ⟨k, lt.trans (Nat.lt_succ_self _), word⟩
    · rintro ⟨k, lt, word⟩
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq | prev
      · have same : k = ⟨j,hj⟩ := Fin.ext eq
        subst k
        exact .inl word
      · exact .inr ⟨k, prev, word⟩

private theorem transfer_mem :
    some a ∈ transferLog true src dst x ↔
    ∃ k : Fin d, a = .read (src+k.val) (x k) ∨ a = .write (dst+k.val) (x k) := by
  rw [transferLog, List.mem_append, CorrInit.rowLog, loop_mem]
  simp

private theorem interval {r : ℕ} (row : RowAt u r x) :
    (∃ k : Fin d, i = r+k.val ∧ w = x k) ↔ (r ≤ i ∧ i < r+d) ∧ w = u i := by
  constructor
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨⟨Nat.le_add_right .., Nat.add_lt_add_left k.isLt _⟩, (row k).symm⟩
  · rintro ⟨⟨lo, hi⟩, rfl⟩
    let k : Fin d := ⟨i-r, by omega⟩
    have eq : i = r+k.val := (Nat.add_sub_of_le lo).symm
    exact ⟨k, eq, (congrArg u eq).trans (row k)⟩

private theorem read_mem (dst : ℕ) (row : RowAt u src x) :
    some (.read i w) ∈ transferLog true src dst x ↔ (src ≤ i ∧ i < src+d) ∧ w = u i := by
  simpa only [transfer_mem, Access.read.injEq, reduceCtorEq, or_false] using
    (interval (i := i) (w := w) row)

private theorem store_mem (src : ℕ) (row : RowAt u dst x) :
    some (.write i w) ∈ transferLog true src dst x ↔ (dst ≤ i ∧ i < dst+d) ∧ w = u i := by
  simpa only [transfer_mem, Access.write.injEq, reduceCtorEq, false_or] using
    (interval (i := i) (w := w) row)

theorem occurs_iff (e : Execution p B t us roots P s z) :
    Occurs P s (ticks m n us.length) a ↔ some a ∈ accessLog p B t us roots.length := by
  constructor
  · rintro ⟨k, hk, y, hy, acc⟩
    have lt := hk.trans_eq e.length.symm
    rw [← acc, e.logbook k lt y hy]
    exact List.getElem_mem lt
  · intro mem
    obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨y, hy⟩ := (run P k s).support_nonempty
    exact ⟨k, hk.trans_eq e.length, y, hy, (e.logbook k hk y hy).trans eq⟩

private theorem split_log {l r q : Log} :
    some a ∈ List.replicate 24 none ++ (l ++ (r ++ q)) ↔
      some a ∈ l ∨ some a ∈ r ∨ some a ∈ q := by
  simp

/-- A root cell can be loaded only when it is also a payload cell.
In particular the old words at and above the frontier are never loaded. -/
theorem read_iff (h : Entry p B t us roots s.mem) (e : Execution p B t us roots P s z) :
    Occurs P s (ticks m n us.length) (.read i w) ↔
    ((p.matrix ≤ i ∧ i < p.matrix + m*n) ∨ (p.target ≤ i ∧ i < p.target+m) ∨
      (p.moves ≤ i ∧ i < p.moves + us.length*n)) ∧ w = s.mem i := by
  have mat : RowAt s.mem p.matrix (flatX B t) := Edge.tableAt_iff_flat.mp h.matrix
  rw [occurs_iff e, accessLog, split_log, read_mem _ mat, read_mem _ h.target,
    read_mem _ (rows_flat.mp h.moves)]
  tauto

/-- Both directions hold even if a store writes back the old value. -/
theorem store_iff (e : Execution p B t us roots P s z) :
    Occurs P s (ticks m n us.length) (.write i w) ↔
    ((p.x n us.length roots.length ≤ i ∧ i < p.gap m n us.length roots.length) ∨
      (p.table m n us.length roots.length ≤ i ∧ i < p.stop m n us.length roots.length)) ∧
      w = z.mem i := by
  have mat : RowAt z.mem (p.x n us.length roots.length) (flatX B t) :=
    (Edge.tableAt_iff_flat (X := ScoreRAM.clearedX B t)).mp e.output.raw.matrix
  have tar : RowAt z.mem (p.y m n us.length roots.length) (ScoreRAM.clearedV B t) :=
    e.output.raw.target
  have mov : RowAt z.mem (p.table m n us.length roots.length) (flatMoves us) :=
    rows_flat.mp e.output.raw.moves
  rw [occurs_iff e, accessLog, split_log, store_mem _ mat, store_mem _ tar,
    store_mem _ mov, Plan.stop, Plan.gap, Plan.y]
  omega

#print axioms read_iff
#print axioms store_iff

end CVPRelease.CorrSpace
