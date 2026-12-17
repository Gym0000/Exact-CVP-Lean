import ExactCVP.ReleaseWindowStep
import ExactCVP.ReleaseGridRAM
import ExactCVP.ReleaseProjectRows
import ExactCVP.ReleaseScaledWeights
import ExactCVP.ReleaseWeightJoin
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseWindowTableBoundary

/-!
# Preparing the physical shared weight table at a Gram cut

The fixed 191-instruction fragment starts with CutGram. It multiplies the
resident D by the returned Gram denominator in register 214 before reusing
that register. The matrix starts at p = f + n*m + m. Both the rectangular
transpose and the m-word target copy read the intact Gram destination.
The ordered row copy writes exactly N*(n-k) words. Its exclusive end,
returned in 239, is the first writable score address for WeightJoin.

Input registers are m, f, column base, n and k in 210, 211, 212, 216 and 217,
count in 233, D, child base and original rank in 243 through 245, and the
signed variance pair in 56 and 57. Register 235 is computed as
bits(N) + n₀³ + 3, the precision expected by ScaledWeights. Only the variance
is reduced. All data outside the input words and arrays may be arbitrary.

* `runs` accepts a caller window. `of_input` infers the sizes.
* `release` gives the return, all-prefix frame and charge for any current rank.
  The consumer certificate starts in exactly the returned memory.
* `cut_release` exposes the library series result for the reader's rank shape.
* `joined_runs` and `joined_placed` also execute WeightJoin in a single
  452-instruction fragment. `series_runs` identifies the shared series table.
* `Boundary.breakpoint` and `Boundary.dirty_execution` check a relocated
  instance with unequal ranks, repeated children and an unreduced variance.

Build suffixes in order Code, Gather, Blocks, Transfer, Arrays, Scalar,
Runs, Cost, Placed, JoinCost, Join, Example, Boundary, then this entry.
-/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open RationalChart (projectOff)

variable {a c f m n k n₀ : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
    {xs : List (Coeff (n-k))} {A : Basis m n} {t : Fin m → ℚ}
    {P : Program} {s : State}

/-- Even when both supplied words were negative, the two words passed to
the series evaluator are positive and have exactly the supplied quotient. -/
theorem Ready.quotient {Q : ℚ} {B : ℕ} {u : Memory} (out : Ready f X y D k xs Q n₀ B u)
    (hq : 0 < Q) :
    0 < u 217 ∧ 0 < u 218 ∧ (u 217 : ℚ) / u 218 = Q := by
  rw [out.entry.header.num, out.entry.header.den, Int.cast_natCast]
  exact ⟨Rat.num_pos.mpr hq, Int.natCast_pos.mpr Q.den_pos, Rat.num_div_den Q⟩

/-- Read each operand using only addresses decoded from the exported words. -/
theorem Ready.readback {Q : ℚ} {B : ℕ} {u : Memory} (out : Ready f X y D k xs Q n₀ B u) :
    let p := (u 232).toNat
    let rows := (u 230).toNat
    let h := (u 231).toNat
    let target := p + rows*h
    let children := target + rows
    (∀ i : Fin m, ∀ j : Fin (n-k), u (p+i.val*h+j.val) = projected X y k i j) ∧
      (∀ i : Fin m, u (target+i.val) = (GramCore.run X y k).target i) ∧
      (∀ i : Fin xs.length, ∀ j : Fin (n-k), u (children+i.val*h+j.val) = xs.get i j) ∧
      (u 239).toNat = children + (u 233).toNat*h := by
  have hdr := out.entry.header
  simp only [hdr.base, hdr.rows, hdr.stride, hdr.count, out.cursor, Int.toNat_natCast]
  exact ⟨out.entry.matrix,out.entry.target,out.entry.children,rfl⟩

/-- A physical handoff in any live host. The next call needs no instruction
to adjust a register or translate a row. Its parameters depend only on the
original data. All prices include the actual loop and branch instructions. -/
theorem release (l : Layout a c f m n k xs.length)
    (input : Input a c f X y D k xs n₀ s.mem)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ n) (ne : 0 < xs.length) (hq : 0 < variance s.mem)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let N := xs.length
    let h := n-k
    let p := base f m n
    let o := next f m n k N
    let Q := variance s.mem
    let b := precision N n₀
    let B := rawBits s.mem
    let w := ScaledWeights.basisBits X y
    let Y := WeightJoin.tableBits xs.get
    let g := GramActual.field m n w
    let E := writes f m n k N
    let W := inputWindow f X y D k xs n₀ s.mem
    let H := width m n n₀ N.size w (bits D) Y B
    let price := (N+1)*feePoly f.size m n n₀ N.size w (bits D) Y B s.pc.size
    let V := WeightJoin.window o N (g+Y) m h (g+bits D) B b
    ∃ z j, Execution P s z j f X y D k xs n₀ ∧
      Runs W text s.mem (ticks m n k N B) E (fun u =>
        u = z.mem ∧ Ready f X y D k xs Q n₀ B u) ∧
      j ≤ ticks m n k N B ∧ Steps W text s.mem z.mem j ∧ PrefixIn text s.mem j E ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+191 ∧ z.halted = false ∧
      SameOutside E s.mem z.mem ∧ WritePrefix P s j E ∧
      (∀ i ≤ j, ∀ v ∈ (run P i s).support, SameOutside E s.mem v.mem ∧
        Preserved a c f X y k xs s.mem v.mem) ∧
      (∀ i < j, ∀ v ∈ (run P i s).support, s.pc ≤ v.pc ∧ v.pc < z.pc) ∧
      GramRAM.Packed z.mem a X y ∧ Edge.TableAt z.mem c xs.get ∧
      WeightJoin.Entry p (projected X y k) (GramCore.run X y k).target xs.get
        (scale X y D k) Q b z.mem ∧
      z.mem 234 = D * (GramCore.run X y k).denom ∧ 0 < z.mem 234 ∧
      ScaledWeights.Common (projected X y k) (GramCore.run X y k).target (z.mem 234)
        (Projector.image A k) (projectOff A k t) ∧
      z.mem 235 = ↑(N.size + n₀^3 + 3 : ℕ) ∧ z.mem 239 = ↑o ∧
      z.mem 217 = Q.num ∧ z.mem 218 = ↑Q.den ∧
      (0 < z.mem 217 ∧ 0 < z.mem 218 ∧ (z.mem 217 : ℚ) / z.mem 218 = Q) ∧
      (∀ i : Fin N, ∀ r : Fin h, z.mem (rowBase p m h+i.val*h+r.val) = xs.get i r) ∧
      Runs V WeightJoin.text z.mem (WeightJoin.ticks m h N b) (WeightJoin.writes o N)
        (Built f X y D k xs ne Q n₀) ∧
      PrefixBounds P s j (o+n) (H + addressPoly f.size m n N.size s.pc.size + 2) ∧
      (∃ path op, GaussRAM.PriceTrace P s z j path op ∧
        z.time = s.time + ∑ i ∈ Finset.range j, instructionCost (path i).mem (op i)) ∧
      z.time ≤ s.time + price ∧ z.peak ≤ max s.peak (space s.mem + 2*price) ∧
      ∀ more, run P (j+more) s = run P more z := by
  intro N h p o Q b B w Y g E W H price V
  obtain ⟨z,j,out,all⟩ := placed l input rep full hk live
  have x := all P here
  have pay := x.paid
  have orig := preserved l input pay.frame
  obtain ⟨product,positive,common⟩ := out.projection rep full hk
  have sizeBound := ScaledWeights.cut_bounds rep full (ScaledWeights.basis_small X y) le_rfl
    (WeightJoin.table_bound xs.get le_rfl) out.varianceBound
  have header := out.entry.header
  refine ⟨z,j,x,x.runs,pay.count,pay.steps,pay.written,pay.returned,pay.pc,pay.live,
    pay.frame,pay.stores,fun _ hi _ hv => x.during l input hi hv,
    fun _ hi _ hv => EndLeaf.first_return pay hi hv,orig.original,orig.children,out.entry,
    product,positive,common,header.precision.trans ?_,out.cursor,header.num,header.den,
    out.quotient hq,out.entry.children,?_,x.words,pay.trace,pay.cost,pay.peak,pay.resume⟩
  · rw [precision_eq]
    rfl
  · exact ScaledWeights.runs (ScaledWeights.at_cut rep full hk).pos ne hq
      (WeightJoin.precision_pos ..) (base_high l.high) le_rfl sizeBound le_rfl out.entry

/-- The reader specialization uses the original precision rank independently
of both the current rank and the cut. The consumer is ScaledWeights.cut_runs. -/
theorem cut_release {d r : ℕ} {U : Data m (15*d+r)} {A' : Basis m (15*d+r)}
    {zs : List (Coeff (15*d+r-k))} (l : Layout a c f m (15*d+r) k zs.length)
    (input : Input a c f U y D k zs n₀ s.mem)
    (rep : GramRebase.Represents U y D A' t) (full : LinearIndependent ℚ A'.col)
    (hk : k ≤ 15*d+r) (ne : 0 < zs.length) (hq : 0 < variance s.mem)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let p := base f m (15*d+r)
    let h := 15*d+r-k
    let N := zs.length
    let o := scoreBase p m h N
    let b := precision N n₀
    let g := GramActual.field m (15*d+r) (ScaledWeights.basisBits U y)
    let V := WeightJoin.window o N (g+WeightJoin.tableBits zs.get) m h (g+bits D) (rawBits s.mem) b
    ∃ z j, Execution P s z j f U y D k zs n₀ ∧ run P j s = PMF.pure z ∧
      z.pc = s.pc+191 ∧ z.halted = false ∧
      ScaledWeights.Input p U y D k zs (variance s.mem) b z.mem ∧
      Runs V WeightJoin.text z.mem (WeightJoin.ticks m h N b) (WeightJoin.writes o N)
        (ScaledWeights.Output p U y D A' t k zs ne (variance s.mem) n₀) := by
  intro p h N o b g V
  obtain ⟨z,j,out,all⟩ := placed l input rep full hk live
  have x := all P here
  exact ⟨z,j,x,x.paid.returned,x.paid.pc,x.paid.live,out.entry,
    out.cut_runs rep full hk ne hq l.high⟩

#print axioms CutGram.cutText
#print axioms shapeOps
#print axioms pointerOps
#print axioms matrixText
#print axioms targetText
#print axioms transposeText
#print axioms childOps
#print axioms childrenText
#print axioms arraysText
#print axioms countOps
#print axioms Setup.sizeText
#print axioms precisionOps
#print axioms RSA.RAM.Lib.Scalar.normCore
#print axioms exportOps
#print axioms scalarText
#print axioms text
#print axioms program
#print axioms WeightJoin.text
#print axioms joined
#print axioms joinedProgram
#print axioms size
#print axioms length
#print axioms clean
#print axioms joined_size
#print axioms joined_clean
#print axioms Layout.high
#print axioms base_high
#print axioms base_eq
#print axioms Layout.gram
#print axioms mem_trans
#print axioms mem_append
#print axioms chain
#print axioms mem_scalar
#print axioms arrays_exact
#print axioms scalar_run
#print axioms preserved
#print axioms runs
#print axioms of_input
#print axioms rate
#print axioms fee_le
#print axioms placed
#print axioms Ready.projection
#print axioms Ready.quotient
#print axioms Ready.readback
#print axioms Ready.cut_runs
#print axioms release
#print axioms cut_release
#print axioms joined_runs
#print axioms joined_fee_le
#print axioms joined_placed
#print axioms series_runs
#print axioms Boundary.layout
#print axioms Boundary.code
#print axioms Boundary.breakpoint
#print axioms Boundary.dirty_execution
#print axioms Boundary.full_cut
#print axioms Boundary.zero_cut

end CVPRelease.WindowTable
