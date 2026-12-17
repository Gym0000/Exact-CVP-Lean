import ExactCVP.ReleasePairEndStage

/-! # Physical list and scoring readbacks on both sides of the call -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt zm)
open OrientFork (Request Raw read)
open CVPRelease.Flow (Exit)
open Spec (Coeff)
open Edge (TableAt tableView rowView RowAt)

variable {m n p : ℕ} {u : Memory} {r : Request m n} {P Z : Program} {s z : State}
    {T : ℕ → ℕ} {K : ℕ} {μ : PMF (Exit (Coeff n))} {x : Coeff n}

/-- Decode exactly the indicated number of rows. In particular a table
of width zero still returns the right number of empty rows. -/
def rows (u : Memory) (p k n : ℕ) := List.ofFn (tableView u p k n)

theorem rows_eq {xs : List (Coeff n)} (a : TableAt u p xs.get) :
    rows u p xs.length n = xs := by
  have eq : tableView u p xs.length n = xs.get := funext fun i => funext (a i)
  rw [rows,eq,List.ofFn_get]

theorem table_words {xs : List (Coeff n)} :
    TableAt u p xs.get ↔ WordsAt u p (xs.flatMap List.ofFn) := by
  rw [Edge.tableAt_iff_words, List.flatMap_def]
  change WordsAt u p (List.ofFn (fun i => List.ofFn (xs.get i))).flatten ↔ _
  rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem tag {w : Fin n → Bool} (a : RowAt u p (ActualTags.bitLift w)) :
    WarmClear.readTag u p n = w := by
  funext i
  rw [WarmClear.readTag, a i, ActualTags.bitLift]
  cases w i <;> decide

/-- Flat payloads as supplied by the list builders and the shift result
of HotSetup. The last two arrays clear the original B and t together. -/
theorem Entry.of_words (ports : Ports r u) (layout : DenseFeed.Layout (OrientLink.data r))
    (xs : WordsAt u r.x (r.xs.flatMap List.ofFn)) (ys : WordsAt u r.y (r.ys.flatMap List.ofFn))
    (shift : WordsAt u r.shift (List.ofFn (ActualTags.bitLift r.w)))
    (matrix : WordsAt u r.matrix (zm (Matrix.of (ScoreRAM.clearedX r.B r.t))))
    (target : WordsAt u r.target (List.ofFn (ScoreRAM.clearedV r.B r.t)))
    (clean : Guest.Clean r.F u) : Entry r u :=
  ⟨ports,layout,⟨table_words.mpr xs,table_words.mpr ys,Edge.rowAt_iff_words.mpr shift,
    Edge.tableAt_iff_words.mpr matrix, Edge.rowAt_iff_words.mpr target⟩,clean⟩

theorem Entry.readback (a : Entry r u) :
    rows u (u 159).toNat (u 157).toNat n = r.xs ∧
    rows u (u 218).toNat (u 41).toNat n = r.ys ∧
    WarmClear.readTag u (u 158).toNat n = r.w ∧
    tableView u (u 221).toNat m n = ScoreRAM.clearedX r.B r.t ∧
    rowView u (u 222).toNat m = ScoreRAM.clearedV r.B r.t := by
  have b := a.ports
  simp only [b.left,b.countX,b.right,b.countY,b.shift,b.matrix,b.target,Int.toNat_natCast]
  exact ⟨rows_eq a.arrays.xs, rows_eq a.arrays.ys, tag a.arrays.shift,
    funext fun i => funext (a.arrays.matrix i), funext a.arrays.target⟩

theorem bank_readback (a : Raw r u) :
    rows u (u 126).toNat (u 124).toNat n = r.xs ∧
    rows u (u 127).toNat (u 125).toNat n = r.ys ∧
    WarmClear.readTag u (u 128).toNat n = r.w ∧
    tableView u (u 130).toNat m n = ScoreRAM.clearedX r.B r.t ∧
    rowView u (u 131).toNat m = ScoreRAM.clearedV r.B r.t := by
  have b := a.regs
  simp only [b.x,b.u,b.y,b.v,b.shift,b.matrix,b.target,Int.toNat_natCast]
  exact ⟨rows_eq a.left, rows_eq a.right, tag a.shift,
    funext fun i => funext (a.matrix i), funext a.target⟩

theorem Return.words (h : Return r Z s x z) :
    WordsAt z.mem (z.mem 217).toNat (List.ofFn x) :=
  Edge.rowAt_iff_words.mp h.row

theorem Execution.from_memory (h : Execution P Z T K r s μ) (e : Entry r s.mem) :
    μ.map (fun v => rowView v.state.mem (v.state.mem 217).toNat n) =
      Orient.law r.c r.B r.t (WarmClear.readTag s.mem (s.mem 158).toNat n)
        (rows s.mem (s.mem 159).toNat (s.mem 157).toNat n)
        (rows s.mem (s.mem 218).toNat (s.mem 41).toNat n) Z T := by
  obtain ⟨left,right,shift,_⟩ := e.readback
  rw [left,right,shift]
  exact h.read_law

/-- No additional outputs can appear, and every supported logical row is
realized at a live physical return with its actual instruction count. -/
theorem Execution.support_iff (h : Execution P Z T K r s μ) :
    x ∈ (r.law Z T).support ↔
      ∃ e ∈ μ.support, read n e.state.mem = x ∧ Return r Z s x e.state ∧
        e.state ∈ (LinftySVP.Algorithm.run P e.ticks s).support := by
  rw [← h.read_law, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨e,he,rfl⟩
    have post := (h.stage.post e he).1
    exact ⟨e,he,rfl,post.read_eq.symm ▸ post,h.stage.segment.physical e he⟩
  · rintro ⟨e,he,eq,_⟩
    exact ⟨e,he,eq⟩

#print axioms rows_eq
#print axioms Entry.of_words
#print axioms Entry.readback
#print axioms bank_readback
#print axioms Return.words
#print axioms Execution.from_memory
#print axioms Execution.support_iff
end CVPRelease.PairEnd
