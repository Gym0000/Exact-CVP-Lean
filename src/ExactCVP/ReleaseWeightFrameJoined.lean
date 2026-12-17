import ExactCVP.ReleaseWeightFrameCode

/-!
# Recovering the caller's registers through the joined image

The generic normalization contract allows the whole temporary bank.
We instead inspect every possible direct destination of the actual scalar
fragment, and use the placed fetch theorem to restrict its write prefix.
The three gathers and the scoring pass retain their dynamic write proofs.
-/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open LinftySVP.Algorithm (Instr)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open WindowTable (scalarText arrayWrites arrayTicks arrays_exact scalar_run mem_trans
  mem_append shapeRegs array_keep)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

private def validDest : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ =>
    decide ((20 ≤ d ∧ d < 49) ∨ (200 ≤ d ∧ d < 240) ∨ d = 256)
  | .jmpPos .. => true
  | _ => false

private theorem dest_mem {i : Instr} {d endp : ℕ}
    (ok : validDest i = true) (hit : writeTarget v i = some d) :
    d ∈ scratch f endp := by
  rw [mem_scratch]
  cases i <;> simp [writeTarget, validDest] at hit ok <;> omega

/-- This restriction holds even on the sign change and Euclidean loop paths. -/
theorem scalar_prefix {j endp : ℕ} (path : Steps W scalarText v u j) :
    PrefixIn scalarText v j (scratch f endp) := by
  rintro P s rfl live code i hi z hz _ op fetch d hit
  have localRun := PickScan.local_prefix (by rfl) path live code
  obtain ⟨_,lo,up,_⟩ := localRun i hi z hz
  have index := code (z.pc-s.pc) (by
    rw [LinftySVP.Algorithm.Structured.fragment_length]
    omega)
  rw [show s.pc + (z.pc-s.pc) = z.pc by omega,fetch] at index
  have checked : (fragment ctl (lowered scalarText) s.pc).all validDest = true := rfl
  exact dest_mem (List.all_eq_true.mp checked op (List.mem_of_getElem? index.symm)) hit

theorem array_sub (f m l k N : ℕ) :
    arrayWrites f m l k N ⊆ scratch f (limit (next f m l k N) N) := by
  intro i hi
  simp only [arrayWrites, Finset.mem_union, CutGram.mem_writes, shapeRegs, Finset.mem_insert,
    Finset.mem_singleton, mem_trans, mem_append, rowBase, scoreBase, WeightJoin.targetBase,
    base, Nat.succ_mul] at hi
  rw [mem_scratch]
  unfold next limit sums WeightJoin.weights WeightJoin.pairs scoreBase rowBase
    WeightJoin.targetBase base
  omega

theorem join_sub (f m l k N : ℕ) :
    WeightJoin.writes (next f m l k N) N ⊆ scratch f (limit (next f m l k N) N) := by
  intro i hi
  have lo : f ≤ next f m l k N := by
    unfold next scoreBase rowBase WeightJoin.targetBase base
    omega
  rw [WeightJoin.mem_writes] at hi
  rw [mem_scratch]
  omega

/-- The original 191 instructions with a narrower frame and identical values. -/
theorem window_runs (layout : Layout a c f m l k xs.length)
    (input : Input a c f X y D k xs n v) (hk : k ≤ l)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (fit : Edge.FitsTable Y xs.get)
    (raw : rawBits v ≤ B) (hl : l ≤ W.hi) (top : next f m l k xs.length ≤ W.hi)
    (wide : WindowTable.width m l n xs.length.size w e Y B ≤ W.width) :
    Runs W WindowTable.text v (WindowTable.ticks m l k xs.length B)
      (scratch f (limit (next f m l k xs.length) xs.length))
      (WindowTable.Ready f X y D k xs (variance v) n B) := by
  unfold WindowTable.width at wide
  obtain ⟨b,path,arr,zero⟩ := arrays_exact layout input hk ind small hl top (by omega)
    (hd.trans (by omega)) (by omega) (fun i j => (fit i j).trans (by omega))
  have keep := array_keep layout.high path.frame
  unfold rawBits at raw
  obtain ⟨z,j,steps,hj,⟨prec,num,den,bd⟩,fr,_⟩ :=
    scalar_run (B := B) (layout.gram hl top).room zero arr.count
      ((keep 245 (by omega)).trans input.rank) (keep 56 (by omega)) (keep 57 (by omega))
      (by omega) (by omega) (by omega) (by omega)
  have short : RSA.RAM.Lib.Scalar.Trace W (scratch f (limit (next f m l k xs.length) xs.length))
      scalarText b z j := ⟨steps, scalar_prefix steps⟩
  have both := (path.enlarge (array_sub ..)).seq ⟨steps, short.frame, short.prefixIn⟩
  exact ⟨z,_,both.steps,Nat.add_le_add_left hj _,arr.finish layout.high fr prec num den bd,
    both.frame,both.writes⟩

/-- Tight all-prefix contract for the unchanged 452 instructions. -/
theorem joined_runs (layout : Layout a c f m l k xs.length)
    (input : Input a c f X y D k xs n v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ l)
    (ne : 0 < xs.length) (hq : 0 < variance v)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (fit : Edge.FitsTable Y xs.get)
    (raw : rawBits v ≤ B) :
    Runs (joinedWindow f m l k xs.length n w e Y B) joined v
      (joinedTicks m l k xs.length n B) (scratch f (frontier f m l k xs.length))
      (Built f X y D k xs ne (variance v) n) := by
  rw [frontier_pos ne]
  let W := joinedWindow f m l k xs.length n w e Y B
  have top : limit (next f m l k xs.length) xs.length ≤ W.hi := Nat.le_add_right ..
  have endp : next f m l k xs.length ≤ W.hi := by
    unfold limit sums WeightJoin.weights WeightJoin.pairs at top
    omega
  have wp : WindowTable.width m l n xs.length.size w e Y B ≤ W.width := Nat.le_add_right ..
  apply (window_runs layout input hk (rep.independent full) small hd fit raw
    (Nat.le_add_left ..) endp wp).seq_same
  intro b _ ready
  have work := ScaledWeights.runs (W := W) (ScaledWeights.at_cut rep full hk).pos ne hq
    (WeightJoin.precision_pos xs.length n) (WindowTable.base_high layout.high) top
    (ScaledWeights.cut_bounds rep full small hd fit ready.varianceBound)
    (WindowTable.join_wide ..) ready.entry
  exact work.mono (join_sub ..) le_rfl (fun _ _ out => out)

#print axioms scalar_prefix
#print axioms window_runs
#print axioms joined_runs

end CVPRelease.WeightFrame
