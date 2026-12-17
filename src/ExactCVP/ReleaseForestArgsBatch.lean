import ExactCVP.ReleaseForestArgsLayout

/-!
# Reading the header for the next physical pass

The tape size below is a specification of what a caller reads from the
live registers, with an arbitrary mark width. It includes one binary matrix
per tree and one side bit per digit. All theorems concern actual finite
histories, including failed or empty experiments.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP CVP.IntegerAveraging

variable {x : Args} {m old : Mem} {t B k : ℕ}

/-- Row and column counts read directly from the returned split. -/
def matrixSize (m : ℕ → ℤ) := 15*(m 100).toNat*(m 101).toNat

def currentRank (m : ℕ → ℤ) := 15*(m 100).toNat + (m 101).toNat

def recordSize (m : ℕ → ℤ) (B : ℕ) :=
  B + ((m 102).toNat+1)*(2*((m 102).toNat+1)+1)

def tapeSize (m : ℕ → ℤ) (B : ℕ) :=
  (m 119).toNat * (matrixSize m + (m 103).toNat * recordSize m B)

theorem Header.rank_eq (h : Header x m) (v : x.Valid) : currentRank m = x.l := by
  simpa [currentRank, h.split, h.suffix] using x.split_eq v

theorem Header.matrix_eq (h : Header x m) : matrixSize m = x.matrixCells := by
  simp [matrixSize, h.split, h.suffix, Args.matrixCells]

theorem Header.record_eq (h : Header x m) (B : ℕ) :
    recordSize m B = Front.recordBits B (Front.groupBits x.j) x.j := by
  simp [recordSize, h.inner, Front.recordBits_eq, Front.groupBits]

theorem Header.tape_eq (h : Header x m) (B : ℕ) :
    tapeSize m B = Front.totalBits x.d x.tail x.l x.j x.w B x.reps := by
  rw [Front.totalBits_eq]
  simp only [tapeSize, h.remaining, h.matrix_eq, Args.matrixCells, h.records,
    recordSize, h.inner, Int.toNat_natCast]
  rfl

theorem Header.layout_eq (h : Header x m) (v : x.Valid) :
    (m 118).toNat + (m 119).toNat*(m 116).toNat*currentRank m = (m 113).toNat ∧
    (m 113).toNat + matrixSize m = x.markBase ∧
    (m 113).toNat + matrixSize m + (m 103).toNat*currentRank m = x.markEnd := by
  simp only [h.base, h.remaining, h.limit, h.records, h.free, h.rank_eq v, h.matrix_eq,
    Int.toNat_natCast]
  exact ⟨rfl, rfl, rfl⟩

/-- Irrespective of the eventual mark reader, the header specifies at
least one trial and positive tree budgets. -/
theorem Header.positive (h : Header x m) :
    0 < m 119 ∧ 0 < m 103 ∧ 0 < m 116 := by
  simp only [h.remaining, h.records, h.limit, Int.natCast_pos]
  exact ⟨x.reps_pos, x.arrivals_pos, x.cap_pos⟩

/-- Reuse the two physical budgets on the concrete sheared integer tree. -/
def consume {d t l N : ℕ} (m : ℕ → ℤ) (split : Front.Split d t l)
    (order : Front.Order d t l) (trial : Front.Run d t N l) :=
  Front.loop (IntegerTree.rules (Front.key split order trial.1))
    (m 103).toNat (m 116).toNat PairStream.initial trial.2

theorem Header.consume_eq (h : Header x m) {N : ℕ}
    (split : Front.Split x.d t x.l) (order : Front.Order x.d t x.l) :
    consume (N := N) m split order = Front.runTree split order x.a x.w := by
  funext tr
  simp [consume, Front.runTree, h.records, h.limit, Args.arrivals, Args.cap]

private theorem seed_of_mem {α : Type*} {a : ℕ} (f : Front.Bits a → α)
    (n : ℕ) (tape : Front.Bits (a*n)) {z : α} (hz : z ∈ Front.readList f n tape) :
    ∃ s, z = f s := by
  induction n with
  | zero => simp [Front.readList] at hz
  | succ n ih =>
    rw [Front.readList, List.mem_cons] at hz
    rcases hz with e | mem
    · exact ⟨_, e⟩
    · exact ih _ mem

private theorem record_shape {α : Type*} (p : ℕ) (f : Front.Bits B → α) (j : ℕ)
    (s : Front.Bits (Front.recordBits B p j)) :
    let y := Front.readRecord p f j s
    y.inner.length = j ∧ ∃ b, y.value = f b := by
  induction j with
  | zero =>
    simp only [Front.readRecord, Poisson.baseRecord, List.length_nil]
    exact ⟨trivial, _, rfl⟩
  | succ j ih =>
    obtain ⟨len, b, eq⟩ := ih (Front.cut _ _ s).2
    simp only [Front.readRecord, Poisson.attach, List.length_append, List.length_singleton]
    exact ⟨congrArg (· + 1) len, b, eq⟩

/-- Every trial uses a matrix of the advertised dimensions. Each mark
comes from the sampler for that very matrix and has exactly j inner digits. -/
theorem Header.history (h : Header x m) (sample : Front.Sampler x.d t x.l B)
    (tape : Front.Bits (Front.totalBits x.d t x.l x.j x.w B x.reps)) :
    let hist := Front.readHistory x.j x.w x.reps sample tape
    hist.length = (m 119).toNat ∧
      ∀ tr ∈ hist, (∃ s, tr = Front.readTrial x.j x.w sample s) ∧
        tr.2.length = (m 103).toNat ∧
        ∀ recd ∈ tr.2, recd.inner.length = (m 102).toNat ∧ ∃ b, recd.value = sample tr.1 b := by
  intro hist
  have count : hist.length = x.reps := Front.history_length sample tape
  refine ⟨by simp [count, h.remaining], ?_⟩
  intro tr mem
  obtain ⟨s, rfl⟩ := seed_of_mem (Front.readTrial x.j x.w sample) x.reps tape mem
  refine ⟨⟨s, rfl⟩, ?_, ?_⟩
  · rw [h.records, Int.toNat_natCast]
    exact Front.readList_length _ x.arrivals _
  · intro recd hr
    let z := Front.cut (15*x.d*t)
      (Front.recordBits B (Front.groupBits x.j) x.j*x.arrivals) s
    let M := Front.readMatrix (15*x.d) t z.1
    obtain ⟨b, rfl⟩ := seed_of_mem (Front.readRecord (Front.groupBits x.j) (sample M) x.j)
      x.arrivals z.2 hr
    rw [h.inner, Int.toNat_natCast]
    exact record_shape _ _ _ b

/-- Even after a full burst at every preceding tree, all remaining
caps fit. The bound counts repetitions before any deduplication. -/
theorem Header.prefix_fits (h : Header x m) {N : ℕ}
    (split : Front.Split x.d t x.l) (order : Front.Order x.d t x.l)
    (hist : List (Front.Run x.d t N x.l)) (len : hist.length = x.reps) (k : ℕ) :
    let ys := (hist.take k).flatMap (consume m split order)
    ys.length + (hist.drop k).length*x.cap ≤ x.slots ∧
    x.f + (rowWords ys).length + (hist.drop k).length*x.cap*x.l ≤ (m 113).toNat := by
  intro ys
  have first : ys.length ≤ (hist.take k).length*x.cap := by
    unfold ys
    rw [h.consume_eq]
    exact Front.runForest_length split order x.a x.w _
  have total : (hist.take k).length + (hist.drop k).length = x.reps := by
    rw [← List.length_append, List.take_append_drop, len]
  have room := Nat.add_le_add_right first ((hist.drop k).length*x.cap)
  rw [← Nat.add_mul, total] at room
  refine ⟨room, ?_⟩
  rw [h.free, Int.toNat_natCast, rowWords_length, Nat.add_assoc, ← Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right x.l room) _

/-- Reading the limits from memory yields the exact ordered raw output on
each tape. All its coordinates fit below the first free word. -/
theorem Header.execute (h : Header x m)
    (split : Front.Split x.d t x.l) (order : Front.Order x.d t x.l)
    (sample : Front.Sampler x.d t x.l B)
    (tape : Front.Bits (Front.totalBits x.d t x.l x.j x.w B x.reps)) :
    let hist := Front.readHistory x.j x.w x.reps sample tape
    let ys := Front.execute split order x.j x.a x.w x.reps sample tape
    hist.flatMap (consume m split order) = ys ∧ ys.length ≤ x.slots ∧
      (m 118).toNat + (rowWords ys).length ≤ (m 113).toNat := by
  intro hist ys
  have le : ys.length ≤ x.slots := Front.execute_length ..
  refine ⟨?_, le, ?_⟩
  · rw [h.consume_eq]; rfl
  · rw [h.base, h.free, Int.toNat_natCast, Int.toNat_natCast, rowWords_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

end CVPRelease.ForestArgs
