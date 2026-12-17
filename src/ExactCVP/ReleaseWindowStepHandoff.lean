import ExactCVP.ReleaseWindowStepVariance

/-! # A guarded continuation at the winning lower cut -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- Only the proper branch computes pivot addresses. -/
def locateOps : Ops :=
  [.const r[55] 0, .add r[59] r[200] r[51], .add r[60] r[202] r[51]]

/-- Form the right cross product and its unshared denominator. -/
def fetchOps : Ops :=
  [.const r[63] 16, .mul r[63] r[63] r[205], .mul r[63] r[63] r[205],
   .load r[61] r[59], .mul r[61] r[61] r[209],
   .load r[62] r[60], .mul r[62] r[62] r[215], .mul r[62] r[62] r[215],
   .mul r[62] r[62] r[63]]

/-- Use the winning power in 54. The power in 207 can belong to a loser. -/
def crossOps : Ops :=
  [.mul r[64] r[206] r[206], .mul r[64] r[64] r[64],
   .mul r[65] r[216] r[54], .mul r[65] r[65] r[64],
   .mul r[56] r[65] r[62], .mul r[57] r[209] r[62], .sub r[66] r[61] r[56]]

/-- If the right product wins, add the positive difference to the left.
Both paths take three steps, including the transfer on the nonpositive arm. -/
def raiseOps : Ops := [.add r[56] r[56] r[66], .const r[55] 0]
def chooseMax : Text := .ifPos r[66] (block raiseOps) .skip

def advance : Text := .seq (block locateOps)
  (.seq (block fetchOps) (.seq (block crossOps) chooseMax))

def finish : Text := .ifPos r[58] advance (.atom (.const r[55] 1))
def handoff : Text := .seq (.atom (.sub r[58] r[204] r[51])) finish

/-- One copy of the entire search, followed by a single guarded handoff. -/
def text : Text := .seq search handoff
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem image (pc : ℕ) : program pc = (fragment ctl (lowered setup) pc ++
    PickLoop.program (pc + 15)) ++ fragment ctl (lowered handoff) (pc + 125) := by
  change fragment ctl (.seq (lowered search) (lowered handoff)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, ← search_image]
  rfl

theorem text_size : (lowered text).size = 154 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 154 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem text_checked : VarianceRAM.checked (CenterRAM.image text) = true := by
  change VarianceRAM.checked (program 0) = true
  rw [image, ← search_image]
  exact checked_concat search_checked rfl

theorem text_clean : coinFree (lowered text) = true := rfl

variable {xs : Fin (n-h) → ℚ}

/-- The original inputs, the winning record and the prepared arguments
are all read-only in the continuation. -/
theorem Chosen.frame (out : Chosen a h C p xs s u) (high : 257 ≤ a)
    (f : SameOutside handoffWrites u v) : Chosen a h C p xs s v := by
  have x := out.input.frame high (f.mono handoff_sub)
  have keep (r : ℕ) (hr : r < 55 ∨ 66 < r ∧ r < 256) : v r = u r :=
    f r (by simp only [handoffWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  have ans := out.answer
  have src := ans.source
  have b := ans.saved
  have ctrl := ans.final
  refine ⟨x, (keep _ (by decide)).trans out.scale, (keep _ (by decide)).trans out.num,
    ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, x.rank, ?_, ?_⟩,
      ctrl.frame ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ans.range, ?_, ?_⟩⟩
  · exact (keep _ (by decide)).trans src.nb
  · exact (keep _ (by decide)).trans src.ns
  · exact (keep _ (by decide)).trans src.db
  · exact (keep _ (by decide)).trans src.ds
  · exact (keep _ (by decide)).trans src.len
  · intro j
    rw [(addresses a n h j).1]
    exact x.resident.diag _
  · intro j
    rw [(addresses a n h j).2]
    exact x.resident.prev _
  · exact (keep _ (by decide)).trans src.vn
  · exact (keep _ (by decide)).trans src.vd
  · exact fun r hr => keep _ (by omega)
  · exact (keep _ (by decide)).trans b.index
  · exact (keep _ (by decide)).trans b.lo
  · exact (keep _ (by decide)).trans b.hi
  · exact (keep _ (by decide)).trans b.gap
  · exact (keep _ (by decide)).trans b.pow
  · rw [keep 53 (by decide)]
    exact ans.least
  · rw [keep 53 (by decide)]
    exact ans.first

structure Located (a n h k : ℕ) (u : Memory) : Prop where
  flag : u 55 = 0
  diag : u 59 = ((descriptor a n h).num k : ℤ)
  prev : u 60 = ((descriptor a n h).den k : ℤ)

structure Fetched (p b : Fraction) (D : ℤ) (n : ℕ) (u : Memory) : Prop where
  flag : u 55 = 0
  right : u 61 = b.num * (positivePair p).den
  divisorEq : u 62 = divisor b D n

structure Compared (x y d : ℤ) (u : Memory) : Prop where
  flag : u 55 = 0
  left : u 56 = x
  den : u 57 = d
  diff : u 66 = y - x

theorem locate_exact (l : Room W a h C p H) (out : Chosen a h C p xs s u) :
    Exact W (block locateOps) u 3 handoffWrites (Located a n h (cut xs s n)) := by
  have nb := out.answer.source.nb
  have db := out.answer.source.db
  have lo : u 51 = (cut xs s n : ℤ) := out.answer.saved.lo
  apply Exact.of_block locateOps
  · have top := l.layout.room
    have lim := l.layout.top
    unfold PickScan.cells Arrays.num Arrays.den at lim
    have wb := CenterRAM.addrWord (W := W) (show (descriptor a n h).nb ≤ W.hi by omega)
    have wd := CenterRAM.addrWord (W := W) (show (descriptor a n h).db ≤ W.hi by omega)
    have wc := CenterRAM.addrWord ((cut_le xs s n).trans l.layout.len)
    have wide := l.word
    simp [locateOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, nb, db, lo]
    omega
  · simp [locateOps, writesIn, Named.Op.lower, writeAddress, handoffWrites]
  · constructor <;> simp [locateOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      nb, db, lo, Arrays.num, Arrays.den, descriptor]

#print axioms text
#print axioms program
#print axioms text_checked
#print axioms locate_exact

end CVPRelease.WindowStep
