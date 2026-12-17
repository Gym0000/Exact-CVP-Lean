import ExactCVP.ReleaseWeightFrameBreak

/-! # The table and ticket width of the actual recursive call

The family of matrix-indexed requests is obtained after running the code.
Its cut, index and depth come from the same Projector step as the forest.
The unshaped statement also identifies the table at arbitrary current rank.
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

open CVP.BinaryFiber (Maps)
open Suffix (total lookup)
open ForestCost (Call)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

theorem Result.forest (h : Result f X y D k xs Q n u)
    (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ l) (ne : 0 < xs.length) (hq : 0 < Q) :
    let T := ForestCost.weights A k t Q n xs ne
    let o := next f m l k xs.length
    WeightJoin.Shared o (ForestCost.precision n xs.length) T u ∧
    WordsAt u (u 151).toNat (vw fun j => (Weights.cumulative (lookup T) j : ℤ)) ∧
    WordsAt u (u 152).toNat (xs.flatMap vw) ∧
    ForestCost.ticket A k t Q n xs = Nat.clog 2 (u 25).toNat ∧
    ∀ j : Fin xs.length,
      (u ((u 220).toNat+2*j.val) : ℚ) / (u ((u 220).toNat+2*j.val+1) : ℚ) =
        ForestCost.scores A k t xs j := by
  intro T o
  have built := h.built ne
  have common := ScaledWeights.at_cut rep full hk
  have scores : WeighAll.values (ScaledWeights.fractions (GramRebase.projected X y k)
      (GramCore.run X y k).target xs.get (GramRebase.scale X y D k)) =
      ForestCost.scores A k t xs := by
    funext j
    rw [common.value,ForestCost.scores,Projector.suffixShift_image]
  have sh := built.shared hq
  rw [scores] at sh
  have tab : WeightJoin.Shared o (ForestCost.precision n xs.length) T u := sh
  refine ⟨tab,?_,?_,?_,?_⟩
  · rw [h.ports.cumulative,Int.toNat_natCast,sumBase,ite_eq_right ne.ne']
    exact CenterRAM.coord_fields.mpr tab.cell
  · rw [h.ports.table,Int.toNat_natCast,records,ite_eq_right ne.ne',PickRow.records_iff]
    exact fun j => CenterRAM.coord_fields.mpr (built.entry.children j)
  · rw [ForestCost.ticket,dite_eq_left ne,tab.mass,Int.toNat_natCast]
  · intro j
    have fields := built.built.table.inputs
    rw [fields.base,Int.toNat_natCast,fields.num,fields.den,Int.cast_natCast,← scores,
      WeighAll.values,WeighAll.Fraction.eq]

/-- No rank decomposition is needed for the erased auxiliary reader. -/
theorem recursive {C : Call m} {U : Data m C.rank} {zs : C.Output n}
    (out : Result f U y D (C.cut n) zs Q n u)
    (rep : GramRebase.Represents U y D C.basis C.target)
    (full : LinearIndependent ℚ C.basis.col) (hp : 0 < C.variance)
    (level : Q = C.scale n) :
    (zs.length = 0 → u 150 = 0 ∧ u 113 = ↑f ∧ (C.reader n zs).bits = 0) ∧
    (∀ ne : 0 < zs.length,
      let T := ForestCost.weights C.basis (C.cut n) C.target (C.scale n) n zs ne
      WeightJoin.Shared (next f m C.rank (C.cut n) zs.length)
        (ForestCost.precision n zs.length) T u ∧
      WordsAt u (u 151).toNat (vw fun j => (Weights.cumulative (lookup T) j : ℤ)) ∧
      WordsAt u (u 152).toNat (zs.flatMap vw) ∧
      C.ticketWidth n zs = Nat.clog 2 (u 25).toNat ∧
      (C.reader n zs).bits = (n^3+2)*Nat.clog 2 (u 25).toNat +
        C.cut n * ScalarBounds.tapeBound (C.width n) (n^3)) := by
  subst Q
  constructor
  · intro empty
    refine ⟨?_,?_,?_⟩
    · exact out.ports.count.trans (congrArg (fun L : ℕ => (L : ℤ)) empty)
    · refine out.ports.free.trans ?_
      change (frontier f m C.rank (C.cut n) zs.length : ℤ) = ↑f
      simp [empty,frontier,allocation]
    · rw [C.reader_eq,ForestCost.mark,ite_eq_right (by omega)]
  · intro ne T
    obtain ⟨sh,cum,rows,ticket,_⟩ := out.forest rep full (C.cut_le n) ne
      (ForestCost.variance_pos hp _ _)
    refine ⟨sh,cum,rows,ticket,?_⟩
    rw [C.reader_eq,ForestCost.mark,ite_eq_left ne,Call.ticketWidth,ticket]
    rfl

/-- The level variance is a quotient of the physical signed words. It is
not required to be encoded as a canonical numerator and denominator. -/
theorem at_call {d r : ℕ} {U : Data m (15*d+r)} {A' : Basis m (15*d+r)}
    (s : State) (P : Program) (t : Fin m → ℚ) (Q : ℚ) (n : ℕ)
    (zs : List (Coeff (15*d+r-(Projector.step A' Q n).cut.val)))
    (layout : Layout a c f m (15*d+r) (Projector.step A' Q n).cut.val zs.length)
    (input : Input a c f U y D (Projector.step A' Q n).cut.val zs n s.mem)
    (rep : GramRebase.Represents U y D A' t) (full : LinearIndependent ℚ A'.col)
    (hp : 0 < Q) (level : variance s.mem = Pick.qSq Q n (Projector.step A' Q n).index)
    (live : s.halted = false) (site : At P s.pc (program s.pc)) :
    let C : Call m := ⟨15*d+r,A',t,Q⟩
    ∃ z j, Execution P s z j f U y D (C.cut n) zs n ∧
      run P j s = PMF.pure z ∧ z.pc = s.pc+466 ∧ z.halted = false ∧
      z.mem 150 = ↑zs.length ∧ z.mem 156 = ↑(C.cut n) ∧
      (zs.length = 0 → j = 10 ∧ z.mem 113 = ↑f ∧ (C.reader n zs).bits = 0) ∧
      (∀ ne : 0 < zs.length, ∀ M : Maps (15*d) r,
        Reader f U y D (request A' (C.cut_le n) t Q n (C.step n).index (C.inner n+1) zs ne M)
          z.mem ∧ C.ticketWidth n zs = Nat.clog 2 (z.mem 25).toNat) ∧
      (∀ b, zs.length ≤ ForestCost.rows n b (C.out n) →
        z.time ≤ s.time + (zs.length+1)*feePoly f.size m C.rank n (ForestCost.indexCap n b (C.out n))
          (ScaledWeights.basisBits U y) (bits D) (WeightJoin.tableBits zs.get)
          (rawBits s.mem) s.pc.size) ∧
      (Guest.Clean f s.mem → Guest.Clean (z.mem 113).toNat z.mem) ∧
      ∀ extra, run P (j+extra) s = run P extra z := by
  intro C
  have pos : 0 < variance s.mem := level.symm ▸ ForestCost.variance_pos hp _ _
  obtain ⟨z,j,out,hosts⟩ := placed layout input rep full (C.cut_le n) (fun _ => pos) live
  have x := hosts P site
  obtain ⟨empty,yes⟩ := recursive (C := C) (n := n) (zs := zs) out rep full hp level
  refine ⟨z,j,x,x.paid.returned,x.paid.pc,x.paid.live,out.ports.count,out.ports.cut,
    fun zero => ⟨(x.empty zero).1,(empty zero).2⟩,fun ne M => ⟨?_,(yes ne).2.2.2.1⟩,
    ?_,x.tail,x.paid.resume⟩
  · exact out.every_matrix rep full (C.cut_le n) ne hp level _ M
  · intro b cap
    exact x.paid.cost.trans (Nat.add_le_add_left
      (forest_fee (l := C.rank) (k := C.cut n) (n := n) (b := b) cap _ _ _ _ _ _ _) _)

#print axioms Result.forest
#print axioms recursive
#print axioms at_call

end CVPRelease.WeightFrame
