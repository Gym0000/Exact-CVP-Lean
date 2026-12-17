import ExactCVP.ReleaseWindowTableCost

/-! # Charged execution and the WeightJoin handoff -/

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

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open RationalChart (projectOff)

variable {s z : State} {P : Program} {j : ℕ}

/-- A live execution can be billed in any image at its entry PC.
The same returning state and fuel work for all such images. -/
theorem charge {prog : Text} {cap price : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (free : coinFree (lowered prog) = true) (cert : Runs W prog s.mem cap E post)
    (bound : W.unit (s.pc+(lowered prog).size) * cap ≤ price) (live : s.halted = false) :
    ∃ z j, post z.mem ∧ PickRow.Return W prog s z j E ∧ j ≤ cap ∧
      ∀ P, At P s.pc (fragment ctl (lowered prog) s.pc) →
        PickRow.Charged W P prog s z j cap price E := by
  obtain ⟨b,i,path,hi,res,fr,pre⟩ := cert
  obtain ⟨z,mem,ret⟩ := PickRow.returning live path fr pre
  exact ⟨z,i,mem.symm ▸ res,ret,hi,fun _ code => ret.charge free hi bound code⟩

def fee (f : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (n-k))) (n₀ : ℕ) (s : State) :=
  (xs.length+1) * feePoly f.size m n n₀ xs.length.size (ScaledWeights.basisBits X y)
    (bits D) (WeightJoin.tableBits xs.get) (rawBits s.mem) s.pc.size

/-- All conclusions refer to one host execution, including the scalar loop
whose exact termination time depends on the signed variance pair. -/
structure Execution (P : Program) (s z : State) (j f : ℕ) (X : Data m n) (y : Column m)
    (D : ℤ) (k : ℕ) (xs : List (Coeff (n-k))) (n₀ : ℕ) : Prop where
  paid : PickRow.Charged (inputWindow f X y D k xs n₀ s.mem) P text s z j
    (ticks m n k xs.length (rawBits s.mem)) (fee f X y D k xs n₀ s)
    (writes f m n k xs.length)
  ready : Ready f X y D k xs (variance s.mem) n₀ (rawBits s.mem) z.mem

theorem placed (l : Layout a c f m n k xs.length) (input : Input a c f X y D k xs n₀ s.mem)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (live : s.halted = false) :
    ∃ z j, Ready f X y D k xs (variance s.mem) n₀ (rawBits s.mem) z.mem ∧
      ∀ P, At P s.pc (program s.pc) → Execution P s z j f X y D k xs n₀ := by
  obtain ⟨z,j,out,_,_,all⟩ := charge clean (of_input l input rep full hk)
    (fee_le f m n₀ xs.length (ScaledWeights.basisBits X y) (bits D)
      (WeightJoin.tableBits xs.get) (rawBits s.mem) s.pc hk) live
  exact ⟨z,j,out,fun P code => ⟨all P code,out⟩⟩

theorem Execution.runs (x : Execution P s z j f X y D k xs n₀) :
    Runs (inputWindow f X y D k xs n₀ s.mem) text s.mem
      (ticks m n k xs.length (rawBits s.mem)) (writes f m n k xs.length)
      (fun u => u = z.mem ∧ Ready f X y D k xs (variance s.mem) n₀ (rawBits s.mem) u) :=
  x.paid.toReturn.runs x.paid.count ⟨rfl,x.ready⟩

theorem Execution.during (x : Execution P s z j f X y D k xs n₀)
    (l : Layout a c f m n k xs.length) (input : Input a c f X y D k xs n₀ s.mem)
    {i : ℕ} {v : State} (hi : i ≤ j) (hv : v ∈ (run P i s).support) :
    SameOutside (writes f m n k xs.length) s.mem v.mem ∧ Preserved a c f X y k xs s.mem v.mem :=
  ⟨x.paid.during hi hv, preserved l input (x.paid.during hi hv)⟩

theorem Execution.words (x : Execution P s z j f X y D k xs n₀) :
    let H := width m n n₀ xs.length.size (ScaledWeights.basisBits X y) (bits D)
      (WeightJoin.tableBits xs.get) (rawBits s.mem)
    PrefixBounds P s j (next f m n k xs.length + n)
      (H + addressPoly f.size m n xs.length.size s.pc.size + 2) := by
  intro H
  have ha : (max (next f m n k xs.length + n) (s.pc+191)).size ≤
      addressPoly f.size m n xs.length.size s.pc.size := by
    refine le_trans (Nat.size_le_size (max_le_max ?_ ?_)) (address_le f m n k xs.length s.pc)
    · unfold WeightJoin.limit WeightJoin.sums WeightJoin.weights WeightJoin.pairs
      omega
    · omega
  exact x.paid.bounds.mono le_rfl (Nat.add_le_add_right (Nat.add_le_add_left ha H) 2)

/-- Entry invariants for the actual rational projection, without reducing D. -/
theorem Ready.projection (out : Ready f X y D k xs Q n₀ B u)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    u 234 = D * (GramCore.run X y k).denom ∧ 0 < u 234 ∧
      ScaledWeights.Common (projected X y k) (GramCore.run X y k).target (u 234)
        (Projector.image A k) (projectOff A k t) := by
  rw [out.entry.header.scale]
  have common := ScaledWeights.at_cut rep full hk
  exact ⟨mul_comm _ _, common.pos, common⟩

section Consumer
variable {d r : ℕ} {U : Data m (15*d+r)} {A' : Basis m (15*d+r)}
    {zs : List (Coeff (15*d+r-k))}

/-- Direct application of the library cut theorem to the returned memory. -/
theorem Ready.cut_runs (out : Ready f U y D k zs Q n₀ B u)
    (rep : GramRebase.Represents U y D A' t) (full : LinearIndependent ℚ A'.col)
    (hk : k ≤ 15*d+r) (ne : 0 < zs.length) (hq : 0 < Q) (hf : 257 < f) :
    let p := base f m (15*d+r)
    let h := 15*d+r-k
    let N := zs.length
    let o := scoreBase p m h N
    let b := precision N n₀
    let g := GramActual.field m (15*d+r) (ScaledWeights.basisBits U y)
    let W := WeightJoin.window o N (g+WeightJoin.tableBits zs.get) m h (g+bits D) B b
    Runs W WeightJoin.text u (WeightJoin.ticks m h N b) (WeightJoin.writes o N)
      (ScaledWeights.Output p U y D A' t k zs ne Q n₀) := by
  intro p h N o b g W
  exact ScaledWeights.cut_runs rep full hk ne hq (base_high hf) le_rfl
    (ScaledWeights.cut_bounds rep full (ScaledWeights.basis_small U y) le_rfl
      (WeightJoin.table_bound _ le_rfl) out.varianceBound) le_rfl out.entry

end Consumer

#print axioms charge
#print axioms placed
#print axioms Execution.runs
#print axioms Execution.during
#print axioms Execution.words
#print axioms Ready.projection
#print axioms Ready.cut_runs

end CVPRelease.WindowTable
