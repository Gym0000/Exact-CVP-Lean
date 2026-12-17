import ExactCVP.ReleaseAuxRowsBuffers

/-! # The register blocks, with bounds on each operand read -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

variable {n d r c j J src F w : ℕ} {u v : Memory} {W : Window}
  {C : LevelReuse.Cache (15*d+r)} {hk : c ≤ 15*d+r} {M : Maps (15*d) r}

theorem setup (hd : d = 0) (level : J = j+1) (h : Input C hk j src F u) :
    Runs (window (15*d+r) c J F w) (block setupOps) u 9 (rg 210 7)
      (ShearMatrixRAM.Input (request d r J F)) := by
  subst d J
  let W := window (15*0+r) c (j+1) F w
  have hi := h.front
  have top : F+r*r+r ≤ W.hi := by
    simp only [W, window, Nat.mul_zero, Nat.zero_add]; exact dst_le
  have room : 256 < W.hi := by omega
  have rank : u 153 = r := by simpa using h.rank
  have wf := address_word (w := W) (i := F) (by omega)
  have wn := address_word (w := W) (i := r) (by omega)
  have ws := address_word (w := W) (i := r*r) (by omega)
  have wd := address_word (w := W) (i := F+r*r) (by omega)
  have wide : j+1+16 ≤ (W.env 0).width :=
    (Nat.le_add_right (j+1+16) (ShearRAM.width (15*0+r) w)).trans
      (show W.width ≤ _ by simp only [Window.env]; omega)
  have wj : bits (j : ℤ) ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  simp at wf wn ws wd wj
  have safe : safeBlock W setupOps u := by
    simp [setupOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, h.free, h.level]
    omega
  have wr : writesIn (rg 210 7) setupOps u := by
    simp [setupOps, writesIn, Named.Op.lower, writeAddress, mem_rg]
  refine Runs.block setupOps safe wr ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_,tags rfl⟩
  all_goals simp [setupOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rank,
    h.free, h.level, request, dst]

theorem link (hd : d = 0) (h : Input C hk j src F u)
    (a : ShearMatrixRAM.Input (request d r J F) u)
    (out : ShearMatrixRAM.Output (request d r J F) u) :
    Runs (window (15*d+r) c J F w) (block linkOps) u 6 (rg 210 6)
      (ShearRAM.BatchInput (ptr (15*d+r) c src F) C (Shear.T M J) hk) := by
  let n := 15*d+r
  let W := window n c J F w
  have spaceF := h.room
  have top : F+n*n+n ≤ W.hi := dst_le
  have room : 256 < W.hi := h.layout.room
  have zero : u 210 = 0 := by rw [a.dim]; simp [request, hd]
  have lift : u 216 = (dst n F : ℤ) := a.lift
  have rank : u 153 = n := h.rank
  have wn := address_word (w := W) (i := n) (by omega)
  have wc := address_word (w := W) (i := c) (by omega)
  have wb := address_word (w := W) (i := src) (by omega)
  have ws := address_word (w := W) (i := c*n) (by dsimp only [n] at *; omega)
  have wt : bits (dst n F : ℤ) ≤ (W.env 0).width := address_word top
  simp at wn wc wb ws wt
  have safe : safeBlock W linkOps u := by
    simp [linkOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, h.cut, h.base, zero, lift]
    omega
  have wr : writesIn (rg 210 6) linkOps u := by
    simp [linkOps, writesIn, Named.Op.lower, writeAddress, mem_rg]
  have fr := evalBlock_frame wr
  have data := h.toPacked.keep (v := evalBlock linkOps u)
    (fun i lo _ => fr _ (by rw [mem_rg]; omega))
  have mat : WordsAt (evalBlock linkOps u) F (zm (Shear.T M J)) := by
    intro k
    have := h.front
    exact (fr _ (by rw [mem_rg]; omega)).trans (square hd out k)
  refine Runs.block linkOps safe wr
    ⟨?_,?_,?_,?_,?_,?_,data.lines,data.targets,mat⟩
  all_goals simp [linkOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, rank,
    h.cut, h.base, zero, lift, a.mat, ptr, n, request]

theorem publish (room : 256 < W.hi) (top : next n c F ≤ W.hi)
    (start : u 215 = (dst n F : ℤ)) (stop : u 81 = (next n c F : ℤ)) (zero : u 83 = 0) :
    Runs W (block publishOps) u 2 publishWrites
      (fun v => v 155 = (dst n F : ℤ) ∧ v 113 = (next n c F : ℤ)) := by
  have wd := address_word (dst_le.trans top)
  have wn := address_word top
  simp at wd wn
  have safe : safeBlock W publishOps u := by
    simp [publishOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, start, stop]
    omega
  have wr : writesIn publishWrites publishOps u := by
    simp [publishOps, writesIn, Named.Op.lower, writeAddress, publishWrites]
  apply Runs.block publishOps safe wr
  simp [publishOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero, start, stop]

#print axioms setupOps
#print axioms linkOps
#print axioms publishOps
#print axioms setup
#print axioms link
#print axioms publish

end CVPRelease.AuxRows
