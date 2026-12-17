import ExactCVP.ReleaseWeightFrameRetain

/-! # One deterministic run, including both outcomes of the count test -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open Edge (ExactRun)
open WindowTable (chain)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

def ticks (m l k N n B : ℕ) :=
  if N = 0 then 10 else 5 + joinedTicks m l k N n B + 4

def emptyWrites : Finset ℕ := saveWrites ∪ insert 256 portWrites

/-- The zero path needs only the five physical inputs it reads.
There are no array, basis, scale or variance premises. -/
theorem empty_path (m : ℕ) (room : 256 < W.hi) (hl : l ≤ W.hi) (hk : k ≤ l)
    (hn : n.size ≤ W.width) (hf : f ≤ W.hi)
    (rank : v 216 = ↑l) (orig : v 245 = ↑n) (cut : v 217 = ↑k)
    (count : v 233 = 0) (ptr : v 211 = ↑f) :
    ∃ u, ExactRun W text v u 10 emptyWrites ∧ Ports f m l k 0 n u := by
  obtain ⟨b,start,saved⟩ := save_exact room hl hk hn rank orig cut
  have zero := (start.frame 233 (by decide)).trans count
  have addr := (start.frame 211 (by decide)).trans ptr
  obtain ⟨z,last,out⟩ := empty_exact m room hf saved addr
  have body : Build.Trace W (insert 256 portWrites) (block emptyOps) b z 3 :=
    (show Build.Trace W portWrites (block emptyOps) b z 3 from
      ⟨last.steps,last.frame,last.writes⟩).mono (Finset.subset_insert ..)
  have arm := body.ifNonpos (a := positive) (r := r[233])
    (show ¬ 0 < b 233 by omega) room
    (show bits (b 233) ≤ (W.env 0).width by rw [zero]; exact Nat.zero_le _) (by decide)
  exact ⟨_,chain start (show ExactRun W branch b _ 6 (insert 256 portWrites) from
    ⟨arm.steps,arm.frame,arm.writes⟩),out.control⟩

/-- The intermediate memories are connected by the actual joined text.
The test preceding it changes the PC, clock and peak only. -/
structure SplitRun (W : Window) (v u : Memory) (j f : ℕ) (X : Data m l) (y : Column m)
    (D : ℤ) (k : ℕ) (xs : List (Coeff (l-k))) (n B : ℕ) : Prop where
  stages : ∀ ne : 0 < xs.length, ∃ b z i,
    j = 5+i+4 ∧ i ≤ joinedTicks m l k xs.length n B ∧
    ExactRun W (block saveOps) v b 4 saveWrites ∧ b 233 = ↑xs.length ∧
    ExactRun W joined b z i (scratch f (frontier f m l k xs.length)) ∧
    Saved l n k z ∧ Built f X y D k xs ne (variance v) n z ∧
    ExactRun W (block publishOps) z u 4 portWrites
  zero : xs.length = 0 → j = 10 ∧ ExactRun W text v u 10 emptyWrites

structure Path (W : Window) (v u : Memory) (j f : ℕ) (X : Data m l) (y : Column m)
    (D : ℤ) (k : ℕ) (xs : List (Coeff (l-k))) (n B : ℕ) : Prop where
  work : ExactRun W text v u j (writes f m l k xs.length)
  count : j ≤ ticks m l k xs.length n B
  result : Result f X y D k xs (variance v) n u
  split : SplitRun W v u j f X y D k xs n B

/-- A positive run pays four saves, one taken test, the builder and four exports.
The empty run pays the real nonpositive arm including its two-instruction jump. -/
theorem path (layout : Layout a c f m l k xs.length) (input : Input a c f X y D k xs n v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ l) (hq : 0 < xs.length → 0 < variance v)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (fit : Edge.FitsTable Y xs.get)
    (raw : rawBits v ≤ B) :
    ∃ u j, Path (joinedWindow f m l k xs.length n w e Y B) v u j f X y D k xs n B := by
  let N := xs.length
  let W := joinedWindow f m l k N n w e Y B
  have top : limit (next f m l k N) N ≤ W.hi := Nat.le_add_right ..
  have hf : f ≤ W.hi := by
    unfold limit sums WeightJoin.weights WeightJoin.pairs next scoreBase rowBase
      WeightJoin.targetBase base at top
    omega
  have room : 256 < W.hi := by have := layout.high; omega
  have hl : l ≤ W.hi := Nat.le_add_left ..
  have hn : n.size ≤ W.width := by
    have bound : WindowTable.width m l n N.size w e Y B ≤ W.width := Nat.le_add_right ..
    unfold WindowTable.width at bound
    exact (Setup.size_self n).trans (by omega)
  by_cases z : xs.length = 0
  · obtain ⟨u,work,p⟩ := empty_path m room hl hk hn hf input.cut.count input.rank
      input.cut.visits (input.count.trans (by rw [z]; rfl)) input.cut.pivot
    have sub : emptyWrites ⊆ writes f m l k xs.length := by
      intro i hi
      simp only [emptyWrites, saveWrites, portWrites, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hi
      rw [mem_writes]
      omega
    exact ⟨u,10,work.enlarge sub,by simp [ticks,z],
      ⟨by rw [z]; exact p, fun ne => False.elim (by omega)⟩,
      ⟨fun ne => False.elim (by omega),fun _ => ⟨rfl,work⟩⟩⟩
  have ne := Nat.pos_of_ne_zero z
  obtain ⟨b,start,saved⟩ := save_exact room hl hk hn input.cut.count input.rank input.cut.visits
  obtain ⟨ib,varEq,widthEq⟩ := input_after layout input start.frame
  have middle := joined_runs layout ib rep full hk ne (varEq.symm ▸ hq ne)
    small hd fit (widthEq.trans_le raw)
  rw [varEq] at middle
  obtain ⟨mid,i,steps,hi,h,fr,pre⟩ := middle
  have keep := saved.keep layout.high fr
  obtain ⟨u,last,out⟩ := after_join layout.high top keep h
  have midPath : ExactRun W joined b mid i (scratch f (frontier f m l k N)) := ⟨steps,fr,pre⟩
  have seq := chain midPath last
  have body : Build.Trace W (scratch f (frontier f m l k N) ∪ portWrites)
      positive b u (i+4) := ⟨seq.steps,seq.frame,seq.writes⟩
  have on : 0 < b 233 := by rw [ib.count]; exact Int.natCast_pos.mpr ne
  have word : bits (b 233) ≤ (W.env 0).width := by
    rw [ib.count]
    exact address_word (i := N) (by unfold limit at top; omega)
  have arm := body.ifPos (b := block emptyOps) (r := r[233]) on room word
  have part : ExactRun W branch b u (1+(i+4)) (scratch f (frontier f m l k N) ∪ portWrites) :=
    ⟨arm.steps,arm.frame,arm.writes⟩
  refine ⟨u,_,chain start part,?_,out,⟨fun _ => ⟨b,mid,i,by omega,hi,start,ib.count,
    midPath,keep,h,last⟩,fun bad => False.elim (z bad)⟩⟩
  rw [ticks, ite_eq_right z]
  omega

theorem runs (layout : Layout a c f m l k xs.length) (input : Input a c f X y D k xs n v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ l) (hq : 0 < xs.length → 0 < variance v)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (fit : Edge.FitsTable Y xs.get)
    (raw : rawBits v ≤ B) :
    Runs (joinedWindow f m l k xs.length n w e Y B) text v (ticks m l k xs.length n B)
      (writes f m l k xs.length) (Result f X y D k xs (variance v) n) := by
  obtain ⟨u,j,h⟩ := path layout input rep full hk hq small hd fit raw
  exact ⟨u,j,h.work.steps,h.count,h.result,h.work.frame,h.work.writes⟩

theorem of_input (layout : Layout a c f m l k xs.length) (input : Input a c f X y D k xs n v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ l) (hq : 0 < xs.length → 0 < variance v) :
    Runs (WindowTable.combinedWindow f X y D k xs n v) text v (ticks m l k xs.length n (rawBits v))
      (writes f m l k xs.length) (Result f X y D k xs (variance v) n) :=
  runs layout input rep full hk hq (ScaledWeights.basis_small X y) le_rfl
    (WeightJoin.table_bound _ le_rfl) le_rfl

#print axioms empty_path
#print axioms path
#print axioms runs
#print axioms of_input

end CVPRelease.WeightFrame
