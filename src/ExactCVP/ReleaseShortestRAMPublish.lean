import ExactCVP.ReleaseShortestRAMAccess
import ExactCVP.ReleaseShortestRAMInput

/-! Finish the cached scan by publishing the source for the reverse Pivot scan. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

variable {W : Window} {s y : LinftySVP.Algorithm.Memory} {u m n p q a out w : ℕ} {i : Fin u}
    {X : IntTable m n} {Z : IntTable u n} {v : Fin m → ℤ} {f : Fin u → ℤ}

/-- The second multiplication computes an offset within the coefficient table.
The pointer addition only uses operands within the memory endpoint. -/
theorem publish_exact (lay : TableLayout W p q a out m n u)
    (rank : s 211 = (n : ℤ)) (base : s 214 = (a : ℤ))
    (h : Holding out f 0 i s) :
    ∃ y, Traced W (block publishOps) s y 3 ({50,53} : Finset ℕ) [none,none,none] ∧
      y 50 = (n : ℤ) ∧ y 53 = ((a+i.val*n : ℕ) : ℤ) := by
  have room := lay.room
  have := (lay.select i).zEnd
  have := lay.outEnd
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wa : LinftySVP.Algorithm.addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have offset : LinftySVP.Algorithm.bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W publishOps s := by
    simp [publishOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, base, h.one, h.index, wn, wa, wi, offset, one]
    omega
  have wr : writesIn ({50,53} : Finset ℕ) publishOps s := by
    simp [publishOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock publishOps safe wr, rfl, ?_⟩, ?_, ?_⟩
  · exact Observed.ops _ (by simp [publishOps, Named.Op.lower]) rfl
  · simp [publishOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, rank, h.one]
  · simp [publishOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, base, h.index, rank]

/-- All scores and source arrays remain available after selection. -/
structure Published (p q a out w : ℕ) (X : IntTable m n) (v : Fin m → ℤ)
    (Z : IntTable u n) (i : Fin u) (s : LinftySVP.Algorithm.Memory) : Prop where
  input : TableInput p q a out X v Z s
  cache : RowAt s out (scores X v Z)
  bound : ∀ j : Fin u, LinftySVP.Algorithm.bits (s (out+j.val)) ≤ scoreWidth w m n
  index : s 33 = (i.val : ℤ)
  value : s 220 = scores X v Z i
  rank : s 50 = (n : ℤ)
  ptr : s 53 = ((a+i.val*n : ℕ) : ℤ)
  row : RowAt s (a+i.val*n) (Z i)

theorem keep_input (lay : TableLayout W p q a out m n u)
    (input : TableInput p q a out X v Z s) (fr : SameOutside scanWrites s y) :
    TableInput p q a out X v Z y := by
  have x := lay.xHigh
  have vhi := lay.vHigh
  have z := lay.zHigh
  refine ⟨⟨⟨(fr 210 (by decide)).trans input.args.rows, (fr 211 (by decide)).trans input.args.cols,
    (fr 212 (by decide)).trans input.args.matrix, (fr 213 (by decide)).trans input.args.target,
    (fr 214 (by decide)).trans input.args.coeff⟩, (fr 215 (by decide)).trans input.args.count,
    (fr 216 (by decide)).trans input.args.dest⟩, ?_, ?_, ?_⟩
  · exact fun i j => (fr _ (by rw [mem_scanWrites]; omega)).trans (input.xs i j)
  · exact fun i => (fr _ (by rw [mem_scanWrites]; omega)).trans (input.vs i)
  · exact fun i j => (fr _ (by rw [mem_scanWrites]; omega)).trans (input.zs i j)

theorem finish_exact (hu : 0 < u) (lay : TableLayout W p q a out m n u)
    (written : Written p q a out w X v Z s)
    (width : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W (.seq scanText (block publishOps)) s y (scanTicks u+3) scanWrites
        (scanLog out hu (scores X v Z) ++ [none,none,none]) ∧
      Published p q a out w X v Z (leader (scores X v Z) hu u) y := by
  have res : Resident out (scores X v Z) s :=
    ⟨written.input.args.count, written.input.args.dest, written.values⟩
  have fit : Fits (scoreWidth w m n) (scores X v Z) := by
    intro i
    rw [← written.values i]
    exact written.bound i
  obtain ⟨x, scan, win⟩ := scan_traced hu lay.outHigh lay.outEnd res fit width
  have rank := (scan.frame 211 (by decide)).trans written.input.args.cols
  have base := (scan.frame 214 (by decide)).trans written.input.args.coeff
  obtain ⟨y, put, dim, ptr⟩ := publish_exact lay rank base win
  have path := (scan.enlarge (show minWrites ⊆ scanWrites from Finset.subset_union_left)).seq
    (put.enlarge Finset.subset_union_right)
  have input := keep_input lay written.input path.frame
  have stay (j : Fin u) : y (out+j.val) = s (out+j.val) :=
    path.frame _ (by have := lay.outHigh; rw [mem_scanWrites]; omega)
  refine ⟨y, path, input, fun j => (stay j).trans (written.values j), ?_,
    (put.frame 33 (by decide)).trans win.index, (put.frame 220 (by decide)).trans win.value,
    dim, ptr, input.zs _⟩
  intro j
  rw [stay j]
  exact written.bound j

#print axioms publish_exact
#print axioms finish_exact

end CVPRelease.ShortestRAM
