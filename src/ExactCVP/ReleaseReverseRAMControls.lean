import ExactCVP.ReleaseReverseRAMLayout

/-! # The counter, real squared-width loads, precision and flat tape address -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

def indexWrites : Finset ℕ := {20, 21, 251}
def loadWrites : Finset ℕ := {21, 22, 220, 221, 224}
def prepWrites : Finset ℕ := indexWrites ∪ (loadWrites ∪ {225})

theorem prep_subset : prepWrites ⊆ bankWrites := by
  intro j hj
  simp only [prepWrites, indexWrites, loadWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hj
  simp only [bankWrites, CenterRAM.callWrites, Finset.mem_union, CenterRAM.mem_writes,
    ScalarLoop.mem_writes, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem prep_low {j : ℕ} (hj : j ∈ prepWrites) : j < 248 ∨ j = 251 := by
  simp only [prepWrites, indexWrites, loadWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hj
  omega

variable {W : Window} {a : Bases} {n k w p H Y row : ℕ} {m u : Memory} {q : ℚ}

theorem index_run (b : Layout W a n k w p H Y) (i : Fin k)
    (h : Registers a n row (i.val+1) w p m) :
    Runs W (block indexOps) m 4 indexWrites (fun v =>
      Registers a n row i.val w p v ∧ v 20 = 1 ∧ v 21 = ((a.qs + 2*i.val : ℕ) : ℤ)) := by
  have wr : writesIn indexWrites indexOps m := by
    simp [indexOps, indexWrites, writesIn, Named.Op.lower, writeAddress]
  have fr := evalBlock_frame wr
  refine Runs.block indexOps ?_ wr ⟨h.move ?_ ((fr 249 (by decide)).trans h.rowPtr) ?_, ?_, ?_⟩
  · have room := b.room
    have pair := b.pair i
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have base := address_word (w := W) (show a.qs ≤ W.hi by omega)
    have cnt := address_word (w := W) (show i.val+1 ≤ W.hi by omega)
    have idx := address_word (w := W) (show i.val ≤ W.hi by omega)
    have dbl := address_word (w := W) (show i.val+i.val ≤ W.hi by omega)
    simp at base cnt idx dbl
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.count, h.qsPtr]
    omega
  · intro j _ _ _ ne
    apply fr
    simp only [indexWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  all_goals simp [indexOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.count, h.qsPtr, two_mul]

theorem load_run (b : Layout W a n k w p H Y) (i : Fin k) (fit : Spine.Fits H q)
    (one : m 20 = 1) (ptr : m 21 = ((a.qs + 2*i.val : ℕ) : ℤ))
    (prec : m 255 = (p : ℤ)) (pair : WordsAt m (a.qs + 2*i.val) (qw q)) :
    Runs W (block loadOps) m 7 loadWrites (fun v =>
      v 220 = q.num ∧ v 221 = (q.den : ℤ) ∧ v 224 = (p : ℤ)) := by
  rw [qw, wordsAt_cons, wordsAt_cons] at pair
  have low := b.qsHigh
  have sep : ∀ {j : ℕ}, j ≤ 256 → a.qs + 2*i.val ≠ j := by intros; omega
  have cv : ((a.qs : ℤ) + 2*i.val).toNat = a.qs + 2*i.val := by omega
  have cv1 : ((a.qs : ℤ) + 2*i.val + 1).toNat = a.qs + 2*i.val + 1 := by omega
  have sep' : ∀ {j : ℕ}, j ≤ 256 → a.qs + 2*i.val + 1 ≠ j := by intros; omega
  refine Runs.block loadOps ?_ ?_ ⟨?_, ?_, ?_⟩
  · have room := b.room
    have lim := b.pair i
    have first := address_word (w := W) (show a.qs + 2*i.val ≤ W.hi by omega)
    have second := address_word (w := W) lim.le
    have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have num : bits q.num ≤ (W.env 0).width := fit.size.1.trans b.field
    have den : addressBits q.den ≤ (W.env 0).width := fit.size.2.trans b.field
    simp at first second
    simp (disch := decide) [loadOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, one, ptr, prec, cv, cv1, sep, sep', pair.1, pair.2.1,
      num, den, b.precision]
    omega
  · simp [loadOps, loadWrites, writesIn, Named.Op.lower, writeAddress]
  all_goals simp (disch := decide) [loadOps, evalBlock, Named.Op.lower, eval,
    Finsupp.update_apply, one, ptr, prec, cv, cv1, sep, sep', pair.1, pair.2.1]

theorem cursor_run (b : Layout W a n k w p H Y) (i : Fin k)
    (h : Registers a n row i.val w p m) :
    Runs W (block cursorOps) m 2 {225}
      (fun v => v 225 = (CenterRAM.chunkBase a.src w p i : ℤ)) := by
  apply Runs.block cursorOps
  · have room := b.room
    have lim := b.chunk i
    have cnt := address_word (w := W) (show i.val ≤ W.hi from i.isLt.le.trans b.count)
    have base := address_word (w := W) (show a.src ≤ W.hi by omega)
    have stride := address_word (w := W) (show tapeBound w p ≤ W.hi by omega)
    have mul := address_word (w := W) (show i.val*tapeBound w p ≤ W.hi by omega)
    simp at cnt base stride mul
    simp [cursorOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.count, h.stride, h.tapePtr]
    omega
  · simp [cursorOps, writesIn, Named.Op.lower, writeAddress]
  · simp [cursorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.count, h.stride, h.tapePtr, CenterRAM.chunkBase]

/-- The controls derive from register 251 and the canonical pair in memory.
No caller-supplied cursor or sample is used. -/
theorem prepare_run (b : Layout W a n k w p H Y) (i : Fin k) (fit : Spine.Fits H q)
    (h : Registers a n row (i.val+1) w p m) (pair : WordsAt m (a.qs + 2*i.val) (qw q)) :
    Runs W prepare m 13 prepWrites (fun v =>
      Registers a n row i.val w p v ∧ CenterRAM.Controls v q p (CenterRAM.chunkBase a.src w p i)) := by
  apply (index_run b i h).seq (j := 7+2)
  rintro v fr ⟨hv, one, ptr⟩
  have high := b.qsHigh
  have read : WordsAt v (a.qs + 2*i.val) (qw q) := by
    intro j
    refine (fr _ ?_).trans (pair j)
    simp only [indexWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  apply (load_run b i fit one ptr hv.prec read).seq
  rintro u fr' ⟨num, den, prec⟩
  have hu : Registers a n row i.val w p u := by
    apply hv.frame
    intro j lo _
    apply fr'
    simp only [loadWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  apply (cursor_run b i hu).result
  intro z f cur
  refine ⟨hu.frame ?_, (f 220 (by decide)).trans num, (f 221 (by decide)).trans den,
    (f 224 (by decide)).trans prec, cur⟩
  intro j lo _
  exact f j (by rw [Finset.mem_singleton]; omega)

#print axioms prepare
#print axioms prepare_run

end CVPRelease.ReverseRAM
