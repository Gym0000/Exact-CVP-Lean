import ExactCVP.ReleaseWindowTableJoinCost

/-! # Composition with the actual shared table builder -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

variable {W : Window} {v u : Memory} {a c f m n k n₀ w e Y B : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {xs : List (Coeff (n-k))}
    {A : Basis m n} {t : Fin m → ℚ} {Q : ℚ}

open WeightJoin (limit)

abbrev Built (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (ne : 0 < xs.length) (Q : ℚ) (n₀ : ℕ) :=
  ScaledWeights.Result (base f m n) (projected X y k) (GramCore.run X y k).target
    xs.get (scale X y D k) Q (precision xs.length n₀) ne

/-- Compose in one window, with the operand postcondition discharging
the entry condition for the unmodified 261-instruction fragment. -/
theorem joined_runs (l : Layout a c f m n k xs.length) (input : Input a c f X y D k xs n₀ v)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (ne : 0 < xs.length) (hq : 0 < variance v)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (fit : Edge.FitsTable Y xs.get)
    (raw : rawBits v ≤ B) :
    Runs (joinedWindow f m n k xs.length n₀ w e Y B) joined v
      (joinedTicks m n k xs.length n₀ B) (joinedWrites f m n k xs.length)
      (Built f X y D k xs ne (variance v) n₀) := by
  let W := joinedWindow f m n k xs.length n₀ w e Y B
  have top : limit (next f m n k xs.length) xs.length ≤ W.hi := Nat.le_add_right ..
  have endp : next f m n k xs.length ≤ W.hi := by
    unfold limit WeightJoin.sums WeightJoin.weights WeightJoin.pairs at top
    omega
  have wp : width m n n₀ xs.length.size w e Y B ≤ W.width := Nat.le_add_right ..
  have start := runs l input hk (rep.independent full) small hd fit raw (Nat.le_add_left ..)
    endp wp
  apply start.seq
  intro b _ ready
  have common := ScaledWeights.at_cut rep full hk
  exact ScaledWeights.runs common.pos ne hq (WeightJoin.precision_pos ..)
    (base_high l.high) top (ScaledWeights.cut_bounds rep full small hd fit ready.varianceBound)
    (join_wide ..) ready.entry

/-- Both source regions remain resident through the weight and prefix writes. -/
theorem joined_preserved (l : Layout a c f m n k xs.length)
    (input : Input a c f X y D k xs n₀ v)
    (fr : SameOutside (joinedWrites f m n k xs.length) v u) :
    GramRAM.Packed u a X y ∧ Edge.TableAt u c xs.get ∧
    ∀ i, 256 < i → (i < f ∨ limit (next f m n k xs.length) xs.length ≤ i) → u i = v i := by
  have keep (i : ℕ) (lo : 256 < i)
      (out : i < f ∨ limit (next f m n k xs.length) xs.length ≤ i) : u i = v i :=
    fr i (by rw [mem_joined]; omega)
  have ha := l.colsHigh
  have hc := l.childHigh
  have old := l.colsEnd
  have rows := l.childEnd
  refine ⟨?_, ?_, keep⟩
  · intro j hj i
    have off := Nat.mul_le_mul_right m hj
    rw [Nat.succ_mul] at old
    exact (keep _ (by omega) (.inl (by omega))).trans (input.cut.xs j hj i)
  · intro i j
    have := Edge.flat_bound i j
    exact (keep _ (by omega) (.inl (by omega))).trans (input.children i j)

variable {s : State} {P : Program}

def combinedWindow (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (n₀ : ℕ) (v : Memory) :=
  joinedWindow f m n k xs.length n₀ (ScaledWeights.basisBits X y) (bits D)
    (WeightJoin.tableBits xs.get) (rawBits v)

def combinedFee (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (n₀ : ℕ) (s : State) :=
  (xs.length+1)*joinedFeePoly f.size m n n₀ xs.length.size (ScaledWeights.basisBits X y)
    (bits D) (WeightJoin.tableBits xs.get) (rawBits s.mem) s.pc.size

theorem joined_placed (l : Layout a c f m n k xs.length)
    (input : Input a c f X y D k xs n₀ s.mem)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (ne : 0 < xs.length) (hq : 0 < variance s.mem)
    (live : s.halted = false) (here : At P s.pc (joinedProgram s.pc)) :
    let N := xs.length
    let W := combinedWindow f X y D k xs n₀ s.mem
    let cap := joinedTicks m n k N n₀ (rawBits s.mem)
    let E := joinedWrites f m n k N
    let price := combinedFee f X y D k xs n₀ s
    ∃ z j, PickRow.Charged W P joined s z j cap price E ∧
      Built f X y D k xs ne (variance s.mem) n₀ z.mem ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+452 ∧ z.halted = false ∧
      z.time ≤ s.time + price ∧
      (∀ i ≤ j, ∀ b ∈ (run P i s).support, GramRAM.Packed b.mem a X y ∧
        Edge.TableAt b.mem c xs.get ∧ SameOutside E s.mem b.mem) ∧
      ∀ more, run P (j+more) s = run P more z := by
  intro N W cap E price
  have cert := joined_runs l input rep full hk ne hq (ScaledWeights.basis_small X y) le_rfl
    (WeightJoin.table_bound _ le_rfl) le_rfl
  obtain ⟨z,j,res,_,_,all⟩ := charge joined_clean cert
    (joined_fee_le f m n₀ N (ScaledWeights.basisBits X y) (bits D)
      (WeightJoin.tableBits xs.get) (rawBits s.mem) s.pc hk) live
  have pay := all P here
  refine ⟨z,j,pay,res,pay.returned,pay.pc,pay.live,pay.cost,?_,pay.resume⟩
  intro i hi b hb
  have fr := pay.during hi hb
  obtain ⟨orig,rows,_⟩ := joined_preserved l input fr
  exact ⟨orig,rows,fr⟩

/-- Specialization to the exact series indexed by the reader's child IDs. -/
theorem series_runs {d r : ℕ} {U : Data m (15*d+r)} {A' : Basis m (15*d+r)}
    {zs : List (Coeff (15*d+r-k))} (l : Layout a c f m (15*d+r) k zs.length)
    (input : Input a c f U y D k zs n₀ v)
    (rep : GramRebase.Represents U y D A' t) (full : LinearIndependent ℚ A'.col)
    (hk : k ≤ 15*d+r) (ne : 0 < zs.length) (hq : 0 < variance v) :
    Runs (combinedWindow f U y D k zs n₀ v) joined v
      (joinedTicks m (15*d+r) k zs.length n₀ (rawBits v)) (joinedWrites f m (15*d+r) k zs.length)
      (ScaledWeights.Output (base f m (15*d+r)) U y D A' t k zs ne (variance v) n₀) :=
  (joined_runs l input rep full hk ne hq (ScaledWeights.basis_small U y) le_rfl
    (WeightJoin.table_bound _ le_rfl) le_rfl).result fun _ _ res =>
      res.series (ScaledWeights.at_cut rep full hk) hq

#print axioms joined_runs
#print axioms joined_preserved
#print axioms joined_placed
#print axioms series_runs

end CVPRelease.WindowTable
