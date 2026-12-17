import ExactCVP.ReleaseCorrInitLayout

/-! # Computing all eleven live header registers from the eight ports -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)

open LinftySVP.Algorithm (addressBits)
open Config (desc coeff cp up layout)

variable {m n K : ℕ} {p : Config} {u : Memory}

/-- The only live values between the two straight-line blocks. -/
structure Scalars (p : Config) (m n K : ℕ) (u : Memory) : Prop where
  rows : u 18 = ↑m
  cols : u 19 = ↑n
  matrix : u 20 = ↑p.matrixBase
  target : u 21 = ↑p.targetBase
  stride : u 23 = ↑n
  table : u 26 = ↑p.base
  budget : u 28 = ↑p.cap
  moves : u 105 = ↑p.moveBase
  number : u 106 = ↑K

theorem scalar_exact (s : Space p m n (K+1)) (h : Ports p m n K u) :
    ∃ v, ExactRun (p.window m) (block scalarOps) u v 8 headerWrites ∧ Scalars p m n K v := by
  let W := p.window m
  have lim := s.limit
  have bound := s.bounds
  have hi : 256 < W.hi := lim.1
  have small (i : ℕ) (le : i ≤ W.hi) : addressBits i ≤ (W.env 0).width :=
    address_word le
  have a := small m lim.2.2.2.2.1
  have b := small n (by unfold W; omega)
  have c := small p.matrixBase lim.2.2.1
  have d := small p.targetBase lim.2.2.2.1
  have e := small p.base (by unfold W; unfold desc at bound; omega)
  have f := small p.cap lim.2.2.2.2.2
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W scalarOps u := by
    simp [scalarOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.rows, h.cols, h.matrix, h.target,
      h.base, h.budget, a, b, c, d, e, f]
    omega
  have writes : writesIn headerWrites scalarOps u := by
    simp [scalarOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, mem_headerWrites]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  constructor <;> simp [scalarOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval,
    Finsupp.update_apply, h.rows, h.cols, h.matrix, h.target, h.base, h.budget, h.moves, h.number]

theorem pointer_exact (s : Space p m n (K+1)) (h : Scalars p m n K u) :
    ∃ v, ExactRun (p.window m) (block pointerOps) u v 8 headerWrites ∧
      Registers p m n (K+1) v := by
  let W := p.window m
  have lim := s.limit
  have bound := s.bounds
  have hi : 256 < W.hi := lim.1
  have le : p.moveBase ≤ W.hi := lim.2.1
  have small (i : ℕ) (lt : i ≤ W.hi) : bits (i : ℤ) ≤ (W.env 0).width := address_word lt
  have base : addressBits p.base ≤ (W.env 0).width := small _ (by unfold desc at bound; omega)
  have cols : addressBits n ≤ (W.env 0).width := small _ (by omega)
  have num : addressBits K ≤ (W.env 0).width := small _ (by unfold desc at bound; omega)
  have moves : addressBits p.moveBase ≤ (W.env 0).width := small _ le
  have one : bits (1 : ℤ) ≤ (W.env 0).width := small 1 (by omega)
  have ten : bits (10 : ℤ) ≤ (W.env 0).width := small 10 (by omega)
  have total := small (K+1) (by unfold desc at bound; omega)
  have first := small (p.desc (K+1)) (by omega)
  have dst := small (p.coeff (K+1)) (by unfold coeff; omega)
  have prod := small ((K+1)*n) (by unfold cp at bound; omega)
  simp only [coeff, desc, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    at total first dst prod
  have safe : safeBlock W pointerOps u := by
    simp [pointerOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.cols, h.table, h.moves, h.number]
    omega
  have writes : writesIn headerWrites pointerOps u := by
    simp [pointerOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.writeAddress, mem_headerWrites]
  have sub : n ≤ p.moveBase := by omega
  refine ⟨_, ExactRun.ofBlock _ safe writes,
    ⟨⟨le_trans (by decide : 30 ≤ 258) s.high, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  all_goals
    simp [pointerOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.rows, h.cols, h.matrix, h.target, h.stride, h.table, h.budget, h.moves, h.number,
      layout, cp, coeff, desc, up, Nat.cast_sub sub]

theorem header_exact (s : Space p m n (K+1)) (h : Ports p m n K u) :
    (∃ v, ExactRun (p.window m) headerText u v 16 headerWrites ∧ Registers p m n (K+1) v) ∧
    Observed headerText u (List.replicate 16 none) := by
  obtain ⟨v, fst, scalar⟩ := scalar_exact s h
  obtain ⟨w, snd, reg⟩ := pointer_exact s scalar
  have a : Observed (block scalarOps) u (List.replicate 8 none) :=
    Observed.ops _ (by simp [scalarOps, LinftySVP.Algorithm.Structured.Named.Op.lower]) rfl
  have b : Observed (block pointerOps) v (List.replicate 8 none) :=
    Observed.ops _ (by simp [pointerOps, LinftySVP.Algorithm.Structured.Named.Op.lower]) rfl
  exact ⟨⟨w, fst.seq snd, reg⟩, a.seq fst rfl b⟩

#print axioms header_exact

end CVPRelease.CorrInit
