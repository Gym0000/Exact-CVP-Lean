import ExactCVP.ReleaseDedupPayloadScan
import ExactCVP.ReleaseSetupCounters

/-! # From a raw descriptor to the supplied-width interface -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

/-- The only supplied arguments for the scanning entry. In particular the
initial contents of 213, 218 and 219 play no part. -/
structure AutoArgs (s : Mem) (B : Bases) (src dst r m : ℕ) : Prop where
  source : s 210 = (B.source : ℤ)
  rows : s 211 = (r : ℤ)
  dim : s 212 = (m : ℤ)
  keys : s 214 = (B.keys : ℤ)
  marks : s 215 = (B.marks : ℤ)
  ids : s 216 = (B.ids : ℤ)
  dest : s 217 = (B.dest : ℤ)
  srcPtr : s 220 = (src : ℤ)
  dstPtr : s 221 = (dst : ℤ)

structure AutoInput (B : Bases) (src dst : ℕ) (X : IntTable r m) (Y : IntTable r 2)
    (s : Mem) : Prop where
  args : AutoArgs s B src dst r m
  rows : TableAt s B.source X
  pairs : TableAt s src Y

def saveOps : Ops := [.mul r[213] r[21] r[23]]
def widthText : Text := .seq scan (.seq Setup.sizeText (block saveOps))
def widthWrites : Finset ℕ := scanWrites ∪ (Setup.loopWrites ∪ {213})
def widthTicks (r m w : ℕ) := scanTicks (r*m) + ((1 + (w*7 + 3)) + 1)

theorem width_clean : coinFree (lowered widthText) = true := rfl
theorem width_size : (lowered widthText).size = 37 := rfl

theorem mem_widthWrites {a : ℕ} :
    a ∈ widthWrites ↔ (20 ≤ a ∧ a ≤ 27) ∨ a = 213 ∨ a = 256 := by
  simp only [widthWrites, scanWrites, Setup.loopWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  omega

theorem width_sub : widthWrites ∪ writes B dst r m k ⊆ autoWrites B dst r m k := by
  apply Finset.union_subset _ (Finset.subset_insert ..)
  intro a ha
  rw [mem_widthWrites] at ha
  rw [Finset.mem_insert, mem_writes]
  rcases ha with lo | eq | eq
  · exact .inr (.inl (by omega))
  · exact .inl eq
  · exact .inr (.inr (.inr (.inr (.inl eq))))

theorem AutoInput.ready (input : AutoInput B src dst X Y s)
    (lay : Layout W B src dst r m) (fr : SameOutside widthWrites s v)
    (width : v 213 = (w : ℤ)) : Input B src dst w X Y v := by
  have hi := lay.rows.sort.pack.sourceHigh
  have hp := lay.pairs.high
  have a := input.args
  refine ⟨⟨⟨⟨(fr _ (by decide)).trans a.source, (fr _ (by decide)).trans a.rows,
    (fr _ (by decide)).trans a.dim, width, (fr _ (by decide)).trans a.keys⟩,
    (fr _ (by decide)).trans a.marks, (fr _ (by decide)).trans a.ids,
    (fr _ (by decide)).trans a.dest⟩, (fr _ (by decide)).trans a.srcPtr,
    (fr _ (by decide)).trans a.dstPtr⟩, ?_, ?_⟩
  · intro i j
    exact (fr _ (by rw [mem_widthWrites]; omega)).trans (input.rows i j)
  · intro i j
    exact (fr _ (by rw [mem_widthWrites]; omega)).trans (input.pairs i j)

theorem save_run (room : 256 < W.hi) (wide : w ≤ (W.env 0).width)
    (one : s 23 = 1) (value : s 21 = (w : ℤ)) :
    Runs W (block saveOps) s 1 {213} (fun v => v 213 = (w : ℤ)) := by
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : addrBits w ≤ (W.env 0).width := (Setup.size_self _).trans wide
  apply Runs.block
  · simp [saveOps, safeBlock, safeOp, Named.Op.lower, opInstruction,
      operands, memoryAddresses, value, one, wo, wc]
    omega
  · simp [saveOps, writesIn, Named.Op.lower, opWrite]
  · simp [saveOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, value, one]

/-- All data bits are discovered by the text itself. The window hypothesis
certifies the price of this execution and supplies no machine operand. -/
theorem width_run (lay : Layout W B src dst r m) (input : AutoInput B src dst X Y s)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width) :
    Runs W widthText s (widthTicks r m (dataWidth X)) widthWrites
      (Input B src dst (dataWidth X) X Y) := by
  have pack := (lay.rows.packWidth hw).1
  unfold PackRows.wordWidth at pack
  have dim := PackRows.dim_le (dataWidth X) m
  have wm : m.size ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  have space : dataWidth X+1 ≤ (W.env 0).width := by omega
  have area := lay.rows.payload.area
  obtain ⟨v, path, acc, one⟩ := scan_exact area lay.rows.sort.pack.count wm space
    input.args.source input.args.rows input.args.dim input.rows (dataWidth_fits X)
  have len : (peak (flat X) (r*m)).size ≤ (W.env 0).width := by
    rw [← dataWidth_eq]
    omega
  apply (path.runs (post := fun u => u 23 = 1 ∧ u 20 = (peak (flat X) (r*m) : ℤ))
    ⟨one, acc⟩).seq
  rintro y fr ⟨unit, value⟩
  have count := Setup.size_run area.room (by omega) len value
  rw [← dataWidth_eq] at count
  apply count.seq
  intro u pre result
  apply (save_run area.room (by omega) ((pre _ (by decide)).trans unit) result).result
  intro z last out
  exact input.ready lay (fr.union_trans (pre.union_trans last)) out

#print axioms width_size
#print axioms mem_widthWrites
#print axioms width_sub
#print axioms AutoInput.ready
#print axioms save_run
#print axioms saveOps
#print axioms widthText
#print axioms widthTicks
#print axioms width_clean
#print axioms width_run

end CVPRelease.DedupPayload
