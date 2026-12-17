import ExactCVP.ReleaseStableLastRestore

/-!
# Fixed stable last-occurrence program

The caller supplies the three base pointers in 200, 201 and 204, u in 202,
and b in 206. Only the key table needs initial contents. This text writes
the reverse permutation, initializes the binary place itself, invokes the
existing in-place stable radix and distinct text, then restores chronology.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.StableLast

variable {w : Window} {u src ids out b : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {before : Memory}

/-- Arguments of the full text. Register 203, the packed ID area and all
of the output may initially be dirty. -/
structure Input (m : Memory) (src ids out b : ℕ) (f : Fin u → ℕ) : Prop where
  args : Distinct.Args m src ids out u
  count : m 206 = (b : ℤ)
  keys : KeysAt m src f

def prepare : Text := .seq reverseIDs (.atom (.const r[203] 1))
def front : Text := .seq prepare Distinct.sortDistinct
def stableLast : Text := .seq front restore

theorem prepare_clean : coinFree (lowered prepare) = true := rfl
theorem front_clean : coinFree (lowered front) = true :=
  coinFree_seq prepare_clean Distinct.sortDistinct_clean
theorem stableLast_clean : coinFree (lowered stableLast) = true := rfl

/-- Static fragment sizes in instructions, independent of the runtime parameters. -/
theorem stableLast_size : (lowered stableLast).size = 177 := rfl

theorem restore_size : (lowered restore).size = 46 := rfl

def prepareWrites (ids u : ℕ) := Distinct.scanWrites ids u ∪ {203}

theorem mem_prepareWrites {j : ℕ} : j ∈ prepareWrites ids u ↔
    (20 ≤ j ∧ j < 30) ∨ j = 203 ∨ j = 256 ∨ (ids ≤ j ∧ j < ids+u) := by
  simp only [prepareWrites, Finset.mem_union, Finset.mem_singleton, Distinct.mem_scanWrites]
  tauto

theorem prepare_sub (ids out u : ℕ) :
    prepareWrites ids u ⊆ Distinct.sortDistinctWrites ids out u := by
  intro j hj
  rw [Distinct.mem_sortDistinctWrites]
  rw [mem_prepareWrites] at hj
  tauto

theorem restore_sub (ids out u : ℕ) :
    restoreWrites ids out u ⊆ Distinct.sortDistinctWrites ids out u := by
  intro j hj
  rw [Distinct.mem_sortDistinctWrites]
  rw [mem_restoreWrites] at hj
  tauto

theorem setPlace_run (room : 256 < w.hi) :
    Runs w (.atom (.const r[203] 1)) m 1 {203} (fun v => v 203 = 1) := by
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.atom
  · simp [Named.Op.lower]
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, w1]
    omega
  · simp [Named.Op.lower, Op.writeAddress]
  · simp [Named.Op.lower, Op.eval]

/-- The sorting interface obtained by executing the prologue. -/
theorem prepare_run (a : Area w ids u) (ptr : m 201 = (ids : ℤ))
    (rows : m 202 = (u : ℤ)) :
    Runs w prepare m (9*u+7) (prepareWrites ids u)
      (fun v => v 203 = 1 ∧ WordsAt v ids (Radix.encode (backward u))) := by
  apply (reverseIDs_run a ptr rows).seq (j := 1)
  intro v _ words
  apply (setPlace_run a.room).result
  intro z fr place
  have high := a.high
  exact ⟨place, fun j => (fr _ (by simp only [Finset.mem_singleton]; omega)).trans (words j)⟩

theorem Input.frame (h : Input m src ids out b f) (lay : Radix.Layout w src ids u b b)
    (fr : SameOutside (prepareWrites ids u) m s) : Input s src ids out b f := by
  have high := lay.destHigh
  have reg (j : ℕ) (lo : 200 ≤ j) (hi : j ≤ 206) (ne : j ≠ 203) :=
    fr j (by rw [mem_prepareWrites]; omega)
  refine ⟨⟨(reg _ (by decide) (by decide) (by decide)).trans h.args.source,
    (reg _ (by decide) (by decide) (by decide)).trans h.args.stream,
    (reg _ (by decide) (by decide) (by decide)).trans h.args.rows,
    (reg _ (by decide) (by decide) (by decide)).trans h.args.dest⟩,
    (reg _ (by decide) (by decide) (by decide)).trans h.count, ?_⟩
  have low := lay.sourceHigh
  have sep := lay.separate
  unfold apart at sep
  intro i
  exact (fr _ (by rw [mem_prepareWrites]; omega)).trans (h.keys i)

/-- End of the key-ordered stage. The result still exposes the sorted ID
stream, and the untouched output tail refers to the original caller memory. -/
theorem front_run (lay : Radix.Layout w src ids u b b) (fresh : Distinct.Fresh w src ids out u)
    (bound : ∀ i, f i < 2^b) (wide : Radix.PairFits w u) (input : Input m src ids out b f) :
    Runs w front m (9*u+7+(b*(65*u+27)+3+(23*u+9))) (Distinct.sortDistinctWrites ids out u)
      (Distinct.Result m src ids out b f (backward u)) := by
  have buf := Buffers.ofLayout lay fresh
  have sub := Finset.union_subset (prepare_sub ids out u) (Finset.Subset.refl _)
  refine Runs.mono ?_ sub le_rfl (fun _ _ h => h)
  apply (prepare_run buf.work input.args.stream input.args.rows).seq
  rintro v fr ⟨place, words⟩
  have data := input.frame lay fr
  have args : Radix.Args v src ids u 1 :=
    ⟨data.args.source, data.args.stream, data.args.rows, place⟩
  apply (Distinct.sortDistinct_run lay fresh bound wide args data.keys (backward_length u)
    words data.count data.args.dest).result
  intro z _ result
  refine ⟨result.sorted, result.dest, result.output.words, result.output.count,
    result.output.bound, result.output.spec, ?_⟩
  intro j hj hu
  have high := fresh.high
  have sep := fresh.array
  unfold apart at sep
  exact (result.output.untouched j hj hu).trans (fr _ (by rw [mem_prepareWrites]; omega))

/-- In addition to the output, the key table, its pointer, and the final
binary place and bit counter are available to the next RAM fragment. -/
structure Result (before : Memory) (src ids out b : ℕ) (f : Fin u → ℕ) (s : Memory) : Prop where
  output : Output before ids out f s
  source : s 200 = (src : ℤ)
  keys : KeysAt s src f
  place : s 203 = ((2^b : ℕ) : ℤ)
  done : s 206 = 0

/-- Post-pass on the actual output of sortDistinct, preserving the key table. -/
theorem finish_run (lay : Radix.Layout w src ids u b b) (fresh : Distinct.Fresh w src ids out u)
    (h : Distinct.Result before src ids out b f (backward u) m) :
    Runs w restore m (26*u+9*(lastIDs f).length+15) (restoreWrites ids out u)
      (Result before src ids out b f) := by
  have a := h.sorted.saved.args
  have args : Args m ids out u := ⟨a.dest, a.rows, h.dest⟩
  apply (restore_output_run (Buffers.ofLayout lay fresh) args h.output).result
  intro z fr output
  have low := lay.destHigh
  have high := fresh.high
  have reg (j : ℕ) (lo : 200 ≤ j) (hi : j ≤ 206) :=
    fr j (by rw [mem_restoreWrites]; omega)
  refine ⟨output, (reg _ (by decide) (by decide)).trans a.source, ?_,
    (reg _ (by decide) (by decide)).trans a.place, (reg _ (by decide) (by decide)).trans h.sorted.done⟩
  intro i
  have srcHigh := lay.sourceHigh
  have sep := lay.separate
  have sep' := fresh.keys
  unfold apart at sep sep'
  exact (fr _ (by rw [mem_restoreWrites]; omega)).trans (h.sorted.saved.keys i)

/-- Charge the scatter for the number of representatives actually read. -/
theorem stableLast_run_by_length (lay : Radix.Layout w src ids u b b)
    (fresh : Distinct.Fresh w src ids out u) (bound : ∀ i, f i < 2^b)
    (wide : Radix.PairFits w u) (input : Input m src ids out b f) :
    Runs w stableLast m (b*(65*u+27)+58*u+9*(lastIDs f).length+34)
      (Distinct.sortDistinctWrites ids out u) (Result m src ids out b f) := by
  rw [show b*(65*u+27)+58*u+9*(lastIDs f).length+34 =
    9*u+7+(b*(65*u+27)+3+(23*u+9))+(26*u+9*(lastIDs f).length+15) by omega]
  apply (front_run lay fresh bound wide input).seq_same
  intro v _ h
  exact (finish_run lay fresh h).mono (restore_sub ..) le_rfl (fun _ _ r => r)

/-- A uniform instruction budget with all loop exits included. -/
def ticks (u b : ℕ) := b*(65*u+27)+67*u+34

theorem ticks_le (u b : ℕ) : ticks u b ≤ 67*(b+1)*(u+1) := by
  unfold ticks
  rw [Nat.mul_add b, Nat.mul_left_comm b 65, Nat.mul_comm b 27]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
  omega

/-- Main entry. The only initialized data array is the key table. -/
theorem stableLast_run (lay : Radix.Layout w src ids u b b)
    (fresh : Distinct.Fresh w src ids out u) (bound : ∀ i, f i < 2^b)
    (wide : Radix.PairFits w u) (input : Input m src ids out b f) :
    Runs w stableLast m (ticks u b) (Distinct.sortDistinctWrites ids out u)
      (Result m src ids out b f) := by
  refine (stableLast_run_by_length lay fresh bound wide input).mono
    (Finset.Subset.refl _) ?_ (fun _ _ r => r)
  have := lastIDs_length f
  unfold ticks
  omega

end CVPRelease.StableLast
