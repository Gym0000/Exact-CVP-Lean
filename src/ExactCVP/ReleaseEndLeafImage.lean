import ExactCVP.ReleaseEndLeafBudget

/-! # From the reader's return memory to all marked coefficient words -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open scoped Matrix
variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}

/-- The actual prepared read on the entry tape, including fallback choices. -/
def marked (c : Prepared d r D k) :=
  (SeriesRows.prepare c.A c.hk c.t c.Q c.nOrig c.i c.J c.xs).read c.M c.tape

def operandBits (c : Prepared d r D k) (H Y : ℕ) :=
  productWidth (15*d+r) c.leaf.p H Y (ShearRAM.shearBits c.J)

def resultBits (c : Prepared d r D k) (H Y : ℕ) :=
  2 * operandBits c H Y + ScalarBounds.bits (15*d+r)

/-- The destination and dimension in registers 214 and 210 are immediately
usable. All signed coefficients and the unsheared vector remain resident. -/
structure Output (c : Prepared d r D k) (a : Bases) (p dst H Y : ℕ) (m : Memory) : Prop
    extends Resident c a p dst m where
  args : MatVec.Args p a.vec dst (15*d+r) (15*d+r) 1 true m
  vector : WordsAt m a.vec (vw c.leaf.problem.answer)
  words : WordsAt m dst (vw (marked c))
  small : ∀ j : Fin (15*d+r), bits (m (dst+j.val)) ≤ resultBits c H Y

theorem Output.all (out : Output c a p dst H Y m) (j : Fin (15*d+r)) :
    m (dst+j.val) = (SeriesRows.prepare c.A c.hk c.t c.Q c.nOrig c.i c.J c.xs).read
      c.M c.tape j := CenterRAM.coord_fields.mp out.words j

/-- This identity uses the reader's own selected row and its actual reverse
run. No independent vector or equation relating the two tapes is required. -/
theorem image_eq (read : PickRow.Joined c.leaf a H Y m) :
    Shear.T c.M c.J *ᵥ c.leaf.problem.answer = marked c := by
  have vec : (fun j : Fin (15*d+r) => m (a.vec+j.val)) = c.leaf.problem.answer :=
    funext (CenterRAM.coord_fields.mp read.result.words)
  have eq := c.read_eq read
  rw [vec,Shear.applyT_eq] at eq
  exact eq

theorem image_inputs (b : Layout c a p dst) (h : Resident c a p dst m)
    (read : PickRow.Joined c.leaf a H Y m) (fr : SameOutside regs m u) :
    MatVec.Inputs p a.vec (operandBits c H Y) (Shear.T c.M c.J) c.leaf.problem.answer u := by
  have keep (l : ℕ) (high : 256 < l) := fr l (by rw [regs,mem_rg]; omega)
  have mat : Edge.TableAt m p (Shear.T c.M c.J) := Edge.tableAt_iff_words.mpr h.matrix
  have vec : Edge.RowAt m a.vec c.leaf.problem.answer := Edge.rowAt_iff_words.mpr read.result.words
  refine ⟨fun i j => (keep _ ?_).trans (mat i j), fun j => (keep _ ?_).trans (vec j),
    fun i j => (ShearRAM.shear_word c.M c.J i j).trans (Nat.le_add_left ..), fun j => ?_⟩
  · have := b.matrixHigh
    omega
  · have := b.reader.vecHigh
    omega
  · rw [← vec j]
    exact (read.result.small j).trans (Nat.le_add_right ..)

theorem image_output {v : Memory} (b : Layout c a p dst)
    (h : Resident c a p dst m) (read : PickRow.Joined c.leaf a H Y m)
    (fr : SameOutside regs m u) (args : MatVec.Args p a.vec dst (15*d+r) (15*d+r) 1 true u)
    (g : SameOutside (MatVec.writes dst (15*d+r)) u v)
    (result : Edge.RowAt v dst (Shear.T c.M c.J *ᵥ c.leaf.problem.answer)) :
    Output c a p dst H Y v := by
  have lay := b.image H Y
  have input := image_inputs b h read fr
  have desc := (lay.preserved g).1
  have vec := (lay.sources input.data input.vec g).2
  have small := MatVec.image_bits input.matrixBits input.vectorBits
  rw [image_eq read] at result small
  refine ⟨h.frame b ((fr.union_trans g).mono Finset.subset_union_right), ?_,
    Edge.rowAt_iff_words.mp vec, Edge.rowAt_iff_words.mp result, fun j => ?_⟩
  · exact ⟨(desc 210 (by decide) (by decide)).trans args.rows,
      (desc 211 (by decide) (by decide)).trans args.cols,
      (desc 212 (by decide) (by decide)).trans args.matrix,
      (desc 213 (by decide) (by decide)).trans args.vector,
      (desc 214 (by decide) (by decide)).trans args.dest,
      (desc 215 (by decide) (by decide)).trans args.factor,
      (desc 216 (by decide) (by decide)).trans args.flag⟩
  · rw [result j,resultBits,ScalarBounds.bits_eq_size]
    exact small j

/-- All indirect accesses from the adapter through the last row. -/
def accesses (c : Prepared d r D k) (a : Bases) (p dst : ℕ) : Edge.Log :=
  List.replicate 7 none ++ MatVec.schedule p a.vec dst 1 (Shear.T c.M c.J) c.leaf.problem.answer

theorem accesses_length (c : Prepared d r D k) (a : Bases) (p dst : ℕ) :
    (accesses c a p dst).length = 7 + MatVec.ticks (15*d+r) (15*d+r) := by
  rw [accesses,List.length_append,List.length_replicate,MatVec.schedule_length]

/-- Both subpaths share the actual intermediate memory. The log records
the address and value of every matrix load, vector load and output store. -/
theorem finish_exact (b : Layout c a p dst) (h : Resident c a p dst m)
    (read : PickRow.Joined c.leaf a H Y m) :
    let n := 15*d+r
    let w := window c a p dst H Y
    ∃ u z, Edge.ExactRun w adapter m u 7 regs ∧ MatVec.Args p a.vec dst n n 1 true u ∧
      MatVec.Inputs p a.vec (operandBits c H Y) (Shear.T c.M c.J) c.leaf.problem.answer u ∧
      Edge.ExactRun w MatVec.imageText u z (MatVec.ticks n n) (MatVec.writes dst n) ∧
      Output c a p dst H Y z ∧ Edge.Observed finish m (accesses c a p dst) := by
  intro n w
  have lay := b.image H Y
  obtain ⟨u, moves, args⟩ := adapter_exact lay read.result.pointers.dim read.result.pointers.vecPtr
    h.matPtr h.destPtr
  have input := image_inputs b h read moves.frame
  obtain ⟨z, path, result, log⟩ := MatVec.image_exact lay args input (image_width c a p dst H Y)
  have silent : Edge.Observed adapter m (List.replicate 7 none) :=
    Edge.Observed.ops adapterOps (by simp [adapterOps, Named.Op.lower]) rfl
  exact ⟨u,z,moves,args,input,path,image_output b h read moves.frame args path.frame result,
    silent.seq moves rfl log⟩

#print axioms marked
#print axioms operandBits
#print axioms resultBits
#print axioms accesses
#print axioms Output.all
#print axioms image_eq
#print axioms image_inputs
#print axioms image_output
#print axioms finish_exact

end CVPRelease.EndLeaf
