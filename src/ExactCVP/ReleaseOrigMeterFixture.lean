import ExactCVP.ReleaseOrigMeterPlaced

/-!
# Nonvacuity of the register and memory interface

This fixture is a mathematical witness of an input image. It adds no
initialization routine to the timed program. It allows any independent
rectangular input, both signs in the data, and arbitrary old low scratch.
-/

namespace CVPRelease.OrigMeter.Boundary

open LinftySVP.Algorithm (State Memory)
open RootReturn (Data)
open Spec (Basis basisFields)
open CVPBase.Distance (denominator)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (mem_rg)

variable {m n d a x y : ℕ} {A : Basis m n}

/-- Pack the two original input views consecutively, with no movement rows. -/
def instanceData (A : Basis m n) (t : Fin m → ℚ) (d a x y : ℕ) : Data m n :=
  let matrix := 265 + (basisFields A).length
  ⟨A,t,[],265,matrix,matrix+m*n,matrix+m*n+m,d,a,x,y,0,1⟩

/-- Both dense source arrays, the original Gram columns and the prepared
cache end at the advertised frontier. The raw pair may be unreduced. -/
theorem entry (hn : 0 < n) (hd : 15*d ≤ n) (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (a : ℕ) (hx : 0 < x) (hy : 0 < y)
    (old : Memory) (pc clock peak : ℕ) :
    let D := instanceData A t d a x y
    let g := D.moves
    let G := g + (n+1)*m
    let H := G + CacheRAM.cells n
    ∃ s : State, ListSpine.Entry D H g G s ∧ s.pc = pc ∧ s.time = clock ∧ s.peak = peak ∧
      s.mem 171 = (x:ℤ) ∧ s.mem 172 = (y:ℤ) ∧ s.mem 257 = old 257 := by
  intro D g G H
  let low : ℕ → ℤ := fun i =>
    match i with
    | 113 => H
    | 160 => m
    | 161 => n
    | 162 => g
    | 163 => Twice.inputDen A t
    | 165 => d
    | 166 => a
    | 171 => x
    | 172 => y
    | 180 => D.fields
    | 181 => D.matrix
    | 182 => D.target
    | 183 => D.moves
    | 184 => 0
    | 185 => denominator A t
    | 186 => 0
    | 187 => 1
    | 188 => G
    | j => old j
  let regs : Memory := Finsupp.onFinset (Finset.range 265)
    (fun i => if i < 265 then low i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra bad; simp [bad] at hi)
  let ws := basisFields A ++ (CorrInit.clearedMatrix A t ++ (CorrInit.clearedTarget A t ++
    OriginalCast.bank A t 1 []))
  have mat : (CorrInit.clearedMatrix A t).length = m*n := ShearRAM.matrix_length _
  have vec : (CorrInit.clearedTarget A t).length = m := List.length_ofFn
  have endAt : 265 + ws.length = H := by
    simp only [ws,List.length_append,mat,vec,OriginalCast.bank_length,List.length_nil,
      Nat.zero_mul,Nat.add_zero,H,G,g,D,instanceData,Nat.add_assoc]
  obtain ⟨u,words,frame⟩ := CorrSpace.supply_words regs 265 ws
  have low_eq (i : ℕ) (hi : i < 265) : u i = low i :=
    (frame i (by rw [mem_rg]; omega)).trans (ite_eq_left hi)
  have clean : Guest.Clean H u := by
    intro i hi
    exact (frame i (by rw [mem_rg]; omega)).trans (ite_eq_right (by omega : ¬ i < 265))
  have arr : WordsAt u 265 (basisFields A) ∧
      WordsAt u D.matrix (CorrInit.clearedMatrix A t) ∧
      WordsAt u D.target (CorrInit.clearedTarget A t) ∧
      WordsAt u g (OriginalCast.bank A t 1 []) := by
    unfold ws at words
    rw [ShearRAM.words_append,ShearRAM.words_append,
      ShearRAM.words_append,mat,vec] at words
    exact words
  obtain ⟨cols,cache,_⟩ := OriginalCast.bank_read arr.2.2.2
  have high : 265 ≤ g := by unfold g D instanceData; dsimp only; omega
  have prior : g ≤ H := by unfold H G; omega
  have src : RootReturn.Inputs D H u := by
    have dim : D.matrix + m*n = D.target := rfl
    have tgt : D.target + m = g := rfl
    have field : D.fields + (basisFields D.A).length = D.matrix := rfl
    have start : D.fields = 265 := rfl
    have size : D.us.length = 0 := rfl
    refine ⟨by omega,by omega,by omega,show 257 ≤ g by omega,by omega,by omega,
      by omega,?_,arr.1,Edge.tableAt_iff_words.mpr arr.2.1,
      Edge.rowAt_iff_words.mpr arr.2.2.1,CorrBatch.Rows.nil _ _,⟨hx,hy⟩,show (0:ℤ) < 1 by decide⟩
    rw [size,zero_mul,add_zero]
    exact prior
  let s : State := ⟨pc,u,false,clock,peak⟩
  have save : RootReturn.Entry D H s := by
    refine ⟨src,?_,low_eq 113 (by decide),clean,rfl⟩
    change Spill.snapshot RootReturn.sources u = D.words
    simp only [Spill.snapshot,RootReturn.sources,List.map_cons,List.map_nil]
    simp (disch := decide) only [low_eq]
    rfl
  refine ⟨s,⟨save,full,hn,hd,⟨high,?_⟩,high.trans (Nat.le_add_right ..),le_rfl,
    low_eq 162 (by decide),low_eq 163 (by decide),low_eq 188 (by decide),cols,cache⟩,
    rfl,rfl,rfl,low_eq 171 (by decide),low_eq 172 (by decide),low_eq 257 (by decide)⟩
  exact Nat.le_add_right ..

#print axioms instanceData
#print axioms entry

end CVPRelease.OrigMeter.Boundary
