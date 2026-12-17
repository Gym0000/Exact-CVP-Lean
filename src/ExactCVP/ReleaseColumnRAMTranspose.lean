import ExactCVP.ReleaseColumnRAMAddress

/-!
# Transpose and append on arbitrary signed data

The source occupies exactly m*n+m cells at p, with the vector last.
The second block starts at p+(m*n+m). Both blocks and their pointers are
available on return. No blank destination or blank registers are needed.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open Split (IntTable)
variable {W : Window} {v u : Memory} {m n p q d : ℕ} {X : IntTable m n} {t : Fin m → ℤ}

structure Source (p : ℕ) (X : IntTable m n) (t : Fin m → ℤ) (v : Memory) : Prop where
  args : Args p m n v
  matrix : Edge.TableAt v p X
  target : Edge.RowAt v (p+m*n) t

structure Cached (p q : ℕ) (X : IntTable m n) (t : Fin m → ℤ) (u : Memory) : Prop where
  original : Source p X t u
  pointers : Pointers p q m n u
  columns : Edge.TableAt u q (fun j i => X i j)
  target : Edge.RowAt u (q+n*m) t

theorem Source.keep (h : Source p X t v) (hp : 257 < p)
    (fr : SameOutside (transposeWrites (p+(m*n+m)) (m*n+m)) v u) : Source p X t u := by
  refine ⟨⟨(fr 200 (by rw [mem_transpose]; omega)).trans h.args.cols,
    (fr 204 (by rw [mem_transpose]; omega)).trans h.args.rows,
    (fr 206 (by rw [mem_transpose]; omega)).trans h.args.base⟩, ?_, ?_⟩
  · intro i j
    have := Edge.flat_bound i j
    exact (fr _ (by rw [mem_transpose]; omega)).trans (h.matrix i j)
  · intro i
    exact (fr _ (by rw [mem_transpose]; omega)).trans (h.target i)

theorem Pointers.keep {a : ℕ} (h : Pointers p q m n v) (ha : 256 < a)
    (fr : SameOutside (gatherWrites a d) v u) : Pointers p q m n u :=
  ⟨(fr 213 (by rw [mem_gather]; omega)).trans h.count,
   (fr 214 (by rw [mem_gather]; omega)).trans h.rowTarget,
   (fr 215 (by rw [mem_gather]; omega)).trans h.columns,
   (fr 216 (by rw [mem_gather]; omega)).trans h.target,
   (fr 217 (by rw [mem_gather]; omega)).trans h.next⟩

theorem matrix_indexes (lay : Layout W p m n) (hq : q = p+(m*n+m))
    (src : Source p X t v) (ptr : Pointers p q m n v) (fit : Edge.FitsTable W.width X) :
    Indexes W matrixOps v q (fun i : Fin (n*m) => X i.modNat i.divNat)
      (fun i => p+sourceOffset i) := by
  intro i a fr live
  have hp := lay.high
  have hi := lay.stop
  have args : Args p m n a :=
    ⟨(fr 200 (by rw [mem_gather]; omega)).trans src.args.cols,
     (fr 204 (by rw [mem_gather]; omega)).trans src.args.rows,
     (fr 206 (by rw [mem_gather]; omega)).trans src.args.base⟩
  have base := (fr 215 (by rw [mem_gather]; omega)).trans ptr.columns
  obtain ⟨b, path, next, addr⟩ := matrix_trace i lay args hq base live
  have bound := source_bound i
  dsimp only
  refine ⟨b, path, next, addr, by omega, ?_, (fit _ _).trans (env_width _)⟩
  rw [path.frame _ (by rw [mem_work]; omega), fr _ (by rw [mem_gather]; omega)]
  simpa only [Nat.add_assoc, sourceOffset] using src.matrix i.modNat i.divNat

theorem target_indexes (lay : Layout W p m n) (hq : q = p+(m*n+m))
    (src : Source p X t v) (ptr : Pointers p q m n v) (fit : Edge.Fits W.width t) :
    Indexes W targetOps v (q+n*m) t (fun i => p+m*n+i.val) := by
  intro i a fr live
  have hp := lay.high
  have hi := lay.stop
  have eq := Nat.mul_comm n m
  have left := (fr 214 (by rw [mem_gather]; omega)).trans ptr.rowTarget
  have right := (fr 216 (by rw [mem_gather]; omega)).trans ptr.target
  obtain ⟨b, path, next, addr⟩ :=
    target_trace i lay.room (by omega) (by omega) left right live
  dsimp only
  refine ⟨b, path, next, addr, by omega, ?_, (fit i).trans (env_width _)⟩
  rw [path.frame _ (by rw [mem_work]; omega), fr _ (by rw [mem_gather]; omega)]
  exact src.target i

theorem matrix_gather (lay : Layout W p m n) (hq : q = p+(m*n+m))
    (src : Source p X t v) (ptr : Pointers p q m n v) (fit : Edge.FitsTable W.width X) :
    ∃ u, Trace W (gather 213 matrixOps) v u (gatherTicks (n*m) 7) (gatherWrites q (n*m)) ∧
      Edge.TableAt u q (fun j i => X i j) := by
  have eq := Nat.mul_comm n m
  have hp := lay.high
  have hi := lay.stop
  have count : v 213 = ↑(n*m) := by rw [eq, ptr.count]
  obtain ⟨u, path, data⟩ := gather_trace (r := 213) (by omega) (by omega) (by decide)
    count (matrix_indexes lay hq src ptr fit)
  exact ⟨u, path, Edge.tableAt_iff_flat.mpr data⟩

theorem target_gather (lay : Layout W p m n) (hq : q = p+(m*n+m))
    (src : Source p X t v) (ptr : Pointers p q m n v) (fit : Edge.Fits W.width t) :
    ∃ u, Trace W (gather 204 targetOps) v u (gatherTicks m 3) (gatherWrites (q+n*m) m) ∧
      Edge.RowAt u (q+n*m) t := by
  have eq := Nat.mul_comm n m
  have hp := lay.high
  have hi := lay.stop
  exact gather_trace (r := 204) (by omega) (by omega) (by decide)
    src.args.rows (target_indexes lay hq src ptr fit)

theorem transpose_trace (lay : Layout W p m n) (src : Source p X t v)
    (matrix : Edge.FitsTable W.width X) (target : Edge.Fits W.width t) :
    let l := m*n+m
    let q := p+l
    ∃ u, Trace W transposeText v u (transposeTicks m n) (transposeWrites q l) ∧
      Cached p q X t u := by
  let q := p+(m*n+m)
  have hp := lay.high
  have high : 256 < q := by unfold q; omega
  have eq := Nat.mul_comm n m
  have subM : gatherWrites q (n*m) ⊆ transposeWrites q (m*n+m) := by
    intro i hi
    rw [mem_gather] at hi
    rw [mem_transpose]
    omega
  have subT : gatherWrites (q+n*m) m ⊆ transposeWrites q (m*n+m) := by
    intro i hi
    rw [mem_gather] at hi
    rw [mem_transpose]
    omega
  obtain ⟨a, head, ptr⟩ := pointer_trace lay src.args
  have init := head.enlarge (show pointerWrites ⊆ transposeWrites q (m*n+m) from
    Finset.subset_union_left)
  have source := src.keep hp init.frame
  obtain ⟨b, first, cols⟩ := matrix_gather lay (q := q) rfl source ptr matrix
  have mid := ptr.keep high first.frame
  obtain ⟨u, last, rhs⟩ := target_gather lay (q := q) rfl
    (source.keep hp (first.enlarge subM).frame) mid target
  have path := init.seq ((first.enlarge subM).seq (last.enlarge subT))
  refine ⟨u, path, src.keep hp path.frame, mid.keep (by omega) last.frame, ?_, rhs⟩
  intro j i
  have := Edge.flat_bound j i
  exact (last.frame _ (by rw [mem_gather]; omega)).trans (cols j i)

/-- Composable call with the caller's window. Neither signed input is
restricted to denominator-kernel outputs. -/
theorem transpose_run (lay : Layout W p m n) (src : Source p X t v)
    (matrix : Edge.FitsTable W.width X) (target : Edge.Fits W.width t) :
    let l := m*n+m
    let q := p+l
    Runs W transposeText v (transposeTicks m n) (transposeWrites q l) (Cached p q X t) := by
  obtain ⟨_, path, out⟩ := transpose_trace lay src matrix target
  exact path.toExactRun.runs out

/-- A canonical window reserves just the two data blocks. -/
def cacheWindow (p m n w : ℕ) : Window :=
  DenomRAM.window (p+(m*n+m)+(m*n+m)) (max w (DenomRAM.addrLen n))

theorem cache_layout (hp : 257 < p) (m n w : ℕ) : Layout (cacheWindow p m n w) p m n :=
  ⟨hp, le_rfl, by rw [cacheWindow, DenomRAM.addrLen_eq]; exact le_max_right ..⟩

theorem transpose {w : ℕ} (hp : 257 < p) (src : Source p X t v)
    (matrix : Edge.FitsTable w X) (target : Edge.Fits w t) :
    let l := m*n+m
    let q := p+l
    Runs (cacheWindow p m n w) transposeText v (transposeTicks m n)
      (transposeWrites q l) (Cached p q X t) :=
  transpose_run (cache_layout hp _ _ _) src
    (fun i j => (matrix i j).trans (le_max_left ..)) (fun i => (target i).trans (le_max_left ..))

#print axioms cacheWindow
#print axioms transpose_trace
#print axioms transpose_run
#print axioms transpose
end CVPRelease.ColumnRAM
