import ExactCVP.ReleaseWeightFrameForest

/-! # The physical end of the call and direct reuse of its persistent output -/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}
variable {P : Program} {s z b : State} {j i : ℕ}

/-- The original machine entry as flat words. The signed variance is
observed separately in 56 and 57. These words need no normal-form proof. -/
theorem input_iff :
    Input a c f X y D k xs n v ↔
      WordsAt v 210 [m,f,a] ∧ WordsAt v 216 [l,k] ∧ v 233 = ↑xs.length ∧
      WordsAt v 243 [D,c,n] ∧ WordsAt v a (zm (Matrix.of X)) ∧
      WordsAt v (a+l*m) (vw y) ∧ WordsAt v c (xs.flatMap vw) := by
  simp only [wordsAt_cons,wordsAt_nil,and_true,← Edge.tableAt_iff_words,
    CenterRAM.coord_fields,PickRow.records_iff]
  constructor
  · intro h
    obtain ⟨mat,target⟩ := GramRAM.packed_iff.mp h.cut.xs
    exact ⟨⟨h.cut.dim,h.cut.pivot,h.cut.original⟩,⟨h.cut.count,h.cut.visits⟩,h.count,
      ⟨h.den,h.origin,h.rank⟩,mat,target,h.children⟩
  · rintro ⟨⟨dim,ptr,orig⟩,⟨len,cut⟩,cnt,⟨den,child,rank⟩,mat,target,rows⟩
    exact ⟨⟨⟨dim,ptr,orig,len,GramRAM.packed_iff.mpr ⟨mat,target⟩⟩,cut⟩,
      den,child,cnt,rank,rows⟩

/-- The last allocated cell is the positive total. This rules out an
earlier clean frontier on any nonempty return, even on dirty inputs. -/
theorem Result.last (h : Result f X y D k xs Q n u) (ne : 0 < xs.length) (hq : 0 < Q) :
    u ((u 113).toNat-1) = u 25 ∧ 0 < u 25 := by
  have sh := (h.built ne).shared hq
  constructor
  · rw [h.ports.free,Int.toNat_natCast,frontier_pos ne,limit,Nat.add_sub_assoc ne]
    exact sh.last
  · rw [sh.mass]
    exact Int.natCast_pos.mpr sh.positive

/-- An equality characterization of the clean tails at or above the
incoming free pointer. It covers the unchanged cursor in the empty case. -/
theorem Execution.clean_iff (x : Execution P s z j f X y D k xs n)
    (old : Guest.Clean f s.mem) (hq : 0 < xs.length → 0 < variance s.mem)
    {p : ℕ} (hp : f ≤ p) :
    Guest.Clean p z.mem ↔ (z.mem 113).toNat ≤ p := by
  constructor
  · intro clear
    by_cases zero : xs.length = 0
    · rw [x.result.ports.free,zero,Int.toNat_natCast]
      simpa [frontier,allocation] using hp
    have ne := Nat.pos_of_ne_zero zero
    obtain ⟨last,pos⟩ := x.result.last ne (hq ne)
    by_contra! lt
    exact pos.ne' (last.symm.trans (clear _ (by omega)))
  · exact fun bound d hd => x.tail old d (bound.trans hd)

/-- The prior high frame and the new allocation are decoded using only
the entry and exit pointers. The compiler cannot write the earlier frame. -/
theorem Execution.regions (x : Execution P s z j f X y D k xs n)
    (input : Input a c f X y D k xs n s.mem) :
    (z.mem 113).toNat = (s.mem 211).toNat + allocation m l k xs.length ∧
    (∀ i ≤ j, ∀ b ∈ (run P i s).support, ∀ d, 256 < d →
      (d < (s.mem 211).toNat ∨ (z.mem 113).toNat ≤ d) → b.mem d = s.mem d) ∧
    (∀ i ≤ j, ∀ b ∈ (run P i s).support, ∀ d, (140 ≤ d ∧ d ≤ 149) ∨
      (160 ≤ d ∧ d ≤ 199) ∨ d = 155 ∨ d = 157 ∨ d = 158 → b.mem d = s.mem d) := by
  rw [x.result.ports.free,input.cut.pivot,Int.toNat_natCast,Int.toNat_natCast]
  refine ⟨rfl,?_,?_⟩
  · intro i hi b hb d hd side
    have ok := (x.during hi hb).1
    exact side.elim (ok.prior d hd) (ok.tail d)
  · intro i hi b hb d hd
    exact (x.during hi hb).1.caller d (by omega)

/-- If the caller's next instruction tests 150, the exact following
step falls through on zero and jumps on a positive count. This test
belongs to the continuation and is outside the 466 instructions. -/
theorem Execution.dispatch (x : Execution P s z j f X y D k xs n)
    {target : ℕ} (fetch : P[s.pc+466]? = some (.jmpPos 150 target)) :
    ∃ b : State, run P (j+1) s = PMF.pure b ∧ b.halted = false ∧ b.mem = z.mem ∧
      b.pc = (if xs.length = 0 then s.pc+467 else target) ∧
      b.time = z.time + instructionCost z.mem (.jmpPos 150 target) := by
  have pc : z.pc = s.pc+466 := x.paid.pc
  rw [← pc] at fetch
  refine ⟨testState 150 target z,?_,rfl,rfl,?_,rfl⟩
  · rw [x.paid.resume]
    exact test_run x.paid.live fetch
  · rw [LinftySVP.Algorithm.Structured.testState_pc,x.result.ports.count,pc]
    split <;> split <;> omega

/-- To reuse the arrays after later preparation it suffices to keep the
two pointers and their ranges. The new cursor, chart and pair locations
may be different, and the builder scratch may already have been reused. -/
theorem Reader.reuse {d r : ℕ} {q : EndLeaf.Request d r m k}
    {U : Data m (15*d+r)} (h : Reader f U y D q v)
    (hs : u 151 = v 151) (ht : u 152 = v 152)
    (keep : ∀ a, f ≤ a → a < (v 113).toNat → u a = v a)
    (rows qs mat free : ℕ) :
    ScaledWeights.Handoff q (LeafPorts.bases q (bases u rows qs mat free)) u ∧
    WordsAt u (u 151).toNat (LeafPorts.cumulative q) ∧
    WordsAt u (u 152).toNat (q.xs.flatMap vw) := by
  have ne := q.pos
  have bounds :
      f ≤ (v 152).toNat ∧
      (v 152).toNat + q.xs.length*(15*d+r-k) ≤ (v 151).toNat ∧
      (v 151).toNat + q.xs.length = (v 113).toNat := by
    rw [h.ports.table,h.ports.cumulative,h.ports.free,Int.toNat_natCast,Int.toNat_natCast,
      Int.toNat_natCast,records,sumBase,ite_eq_right ne.ne',ite_eq_right ne.ne',frontier_pos ne]
    unfold limit WeightJoin.sums WeightJoin.weights WeightJoin.pairs next scoreBase rowBase
      WeightJoin.targetBase base
    omega
  have ca : WordsAt u (u 151).toNat (LeafPorts.cumulative q) := by
    rw [hs]
    intro i
    have size : (LeafPorts.cumulative q).length = q.xs.length := List.length_ofFn
    have := i.isLt.trans_eq size
    exact (keep _ (by omega) (by omega)).trans (h.arrays.cumulative i)
  have ra : WordsAt u (u 152).toNat (q.xs.flatMap vw) := by
    rw [ht]
    intro i
    have := i.isLt.trans_eq (PickRow.flat_length q.xs)
    exact (keep _ (by omega) (by omega)).trans (h.arrays.children i)
  exact ⟨⟨(PickRow.cumulative_iff _).mpr (CenterRAM.coord_fields.mp ca),ra⟩,ca,ra⟩

#print axioms input_iff
#print axioms Result.last
#print axioms Execution.clean_iff
#print axioms Execution.regions
#print axioms Execution.dispatch
#print axioms Reader.reuse

end CVPRelease.WeightFrame
