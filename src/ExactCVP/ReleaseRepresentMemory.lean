import ExactCVP.ReleaseRepresentLayout

/-! # Reading the entry data and consuming the contiguous output -/

namespace CVPRelease.Represent

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU
open LinftySVP.Algorithm.Structured renaming At → AtPC
open Split (IntTable)
open Edge (tableView rowView)
open ParityKeys (rowsAt rowsAt_length)
open CleanList (representatives)

variable {m n u p L : ℕ} {W : Window} {B : Bases} {X : IntTable m n}
  {V : Fin m → ℤ} {xs : List (Spec.Coeff n)} {s : CPU} {P : Prog} {v b : Mem}
  {A : Spec.Basis m n} {t : Fin m → ℚ} {e : ℤ}

/-- These thirteen words are the whole calling convention. -/
structure Args (B : Bases) (u m n : ℕ) (v : Mem) : Prop where
  table : ScoreRAM.TableArgs B.matrix B.target B.source B.work.scores m n u v
  extra : Extra B v

theorem Args.input (h : Args B u m n v) :
    Input B (tableView v B.matrix m n) (rowView v B.target m)
      (rowsAt v B.source u n) v := by
  refine ⟨⟨?_, fun _ _ => rfl, fun _ => rfl, ParityKeys.rowsAt_table v B.source u n⟩, h.extra⟩
  rw [rowsAt_length]
  exact h.table

/-- Use the entry memory itself to specify the three input tables. Only
the descriptor and the interpretation of the cleared matrix and target
are required besides the window and layout. -/
theorem from_memory (lay : Layout W B u m n) (args : Args B u m n v)
    (wide : ScoreRAM.scoreWidth (dataWidth v B u m n) m n ≤ W.width)
    (scale : Scaled A t e (tableView v B.matrix m n) (rowView v B.target m)) :
    let X := tableView v B.matrix m n
    let V := rowView v B.target m
    let xs := rowsAt v B.source u n
    Runs W text v (ticks u m n) (writes B X V xs) (Result v B A t X V xs) := by
  have h := args.input
  have layout : Layout W B (rowsAt v B.source u n).length m n := by rwa [rowsAt_length]
  have path := run layout h h.fits (by rwa [rowsAt_length]) scale
  rw [show ticks (rowsAt v B.source u n).length m n = ticks u m n by rw [rowsAt_length]] at path
  exact path

/-- The logical input data can also be inferred for a
placed call. No bound on other words in the initial state is used. -/
theorem from_memory_placed (lay : Layout W B u m n) (args : Args B u m n s.mem)
    (wide : ScoreRAM.scoreWidth (dataWidth s.mem B u m n) m n ≤ W.width)
    (scale : Scaled A t e (tableView s.mem B.matrix m n) (rowView s.mem B.target m))
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+195 ≤ L) :
    ∃ z k, Placed W B A t (tableView s.mem B.matrix m n) (rowView s.mem B.target m)
      (rowsAt s.mem B.source u n) L P s z k := by
  have layout : Layout W B (rowsAt s.mem B.source u n).length m n := by rwa [rowsAt_length]
  exact placed layout args.input args.input.fits (by rwa [rowsAt_length]) scale live code limit

theorem Result.dense_words (h : Result v B A t X V xs b) :
    let ys := representatives A t xs
    WordsAt b B.dest (List.ofFn (fun k : Fin (ys.length*n) => ys.get k.divNat k.modNat)) :=
  h.rows.words

/-- Relate the physical ID at each output rank to both memories. The
equalities are signed word equalities, with no re-encoding or scaling. -/
theorem Result.read (h : Result v B A t X V xs b) (j : Fin (representatives A t xs).length) :
    ∃ i : Fin xs.length,
      b (B.work.out+j.val) = (i.val : ℤ) ∧
      xs.get i = (representatives A t xs).get j ∧
      ∀ c : Fin n, b (B.dest+j.val*n+c.val) = v (B.source+i.val*n+c.val) ∧
        b (B.source+i.val*n+c.val) = v (B.source+i.val*n+c.val) := by
  have len := h.output.dense.count.symm.trans h.rows.count
  rw [List.length_map, Int.natCast_inj] at len
  let a : Fin (ids X V xs).length := ⟨j.val, by rw [len]; exact j.isLt⟩
  let i := (ids X V xs).get a
  have row (c : Fin n) : b (B.dest+j.val*n+c.val) = xs.get i c := by
    have lt : j.val < ((ids X V xs).map xs.get).length := by rw [List.length_map]; exact a.isLt
    simpa only [i, a, List.get_eq_getElem, List.getElem_map] using
      h.output.dense.table ⟨j.val, lt⟩ c
  refine ⟨i, h.output.ready.read a, funext fun c => (row c).symm.trans (h.rows.table j c), ?_⟩
  intro c
  have saved := h.output.saved.original _ (Finset.mem_union_right _ (Edge.row_mem B.source i c))
  exact ⟨(row c).trans ((h.output.saved.rows i c).symm.trans saved), saved⟩

theorem Result.original (h : Result v B A t X V xs b) :
    rowsAt b B.source xs.length n = xs := ParityKeys.rowsAt_eq h.output.saved.rows

theorem Result.ordered (h : Result v B A t X V xs b) :
    (ParityKeys.readPairs B.work b).Pairwise (fun i j => i.1 < j.1) := by
  rw [h.pairs]
  exact CleanList.selectIds_ordered ..

#print axioms Args.input
#print axioms from_memory
#print axioms from_memory_placed
#print axioms Result.dense_words
#print axioms Result.read
#print axioms Result.original
#print axioms Result.ordered

end CVPRelease.Represent
