import ExactCVP.ReleaseGridFilterPlaced

/-! # A four-instruction adapter between two depths -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

variable {e : ℕ}

/-- The caller supplies the second depth in 121. Preserve the cold
descriptor in 122 and 123 while forwarding 212 directly. -/
def switchOps : Ops :=
  [.const r[211] 0, .add r[122] r[119] r[211], .add r[123] r[115] r[211],
    .add r[120] r[121] r[211]]

def switchWrites : Finset ℕ := {211,122,123,120}

def dual : Text := .seq text (.seq (block switchOps) text)
def dualProgram (pc : ℕ) := fragment ctl (lowered dual) pc
def dualSteps (A : Basis m n) (d e : ℕ) (qs : List Width) :=
  fuel A d qs + (4 + fuel A e qs)
def dualTicks (n j : ℕ) := ticks n j + (4 + ticks n j)

theorem dual_size : (lowered dual).size = 320 := rfl

theorem dual_image (pc : ℕ) : dualProgram pc =
    program pc ++ (fragment ctl (lowered (block switchOps)) (pc+158) ++ program (pc+162)) := by
  change fragment ctl (.seq (lowered text) (.seq (lowered (block switchOps)) (lowered text))) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, LinftySVP.Algorithm.Structured.fragment_seq]
  rfl

theorem dual_checked : VarianceRAM.checked (CenterRAM.image dual) = true := by
  change VarianceRAM.checked (dualProgram 0) = true
  rw [dual_image]
  exact WindowStep.checked_concat checked (WindowStep.checked_concat rfl rfl)

theorem dualSteps_le (A : Basis m n) (d e : ℕ) (qs : List Width) :
    dualSteps A d e qs ≤ dualTicks n qs.length :=
  Nat.add_le_add (fuel_le ..) (Nat.add_le_add_left (fuel_le ..) _)

theorem Layout.grow (l : Layout a p b n j) (h : b ≤ k) : Layout a p k n j :=
  ⟨l.cacheHigh, l.gridHigh, l.cacheEnd.trans h, l.gridEnd.trans h⟩

theorem dest_le (A : Basis m n) (b d : ℕ) (qs : List Width) :
    b ≤ dest A b d qs ∧ dest A b d qs ≤ b+2*qs.length :=
  ⟨Nat.le_add_right .., Nat.add_le_add_left (Nat.mul_le_mul_left _ (length_le ..)) _⟩

theorem free_port (hb : 257 ≤ b) (hr : 121 ≤ r ∧ r ≤ 123) : r ∉ writes b k := by
  rw [mem_writes]
  rintro (hit | hit | hit)
  · omega
  · rw [mem_scratch] at hit
    rcases hit with h|h
    · have := WindowStep.mem_writes.mp (WindowStep.search_sub h)
      omega
    · omega
  · omega

structure Saved (A : Basis m n) (b d : ℕ) (qs : List Width) (u : Memory) : Prop where
  base : u 122 = (b : ℤ)
  count : u 123 = ((accepted A d qs).length : ℤ)
  table : WordsAt u b (pack (accepted A d qs))

theorem Saved.frame (h : Saved A b d qs u) (hb : 257 ≤ b)
    (f : SameOutside (writes (dest A b d qs) j) u v) : Saved A b d qs v := by
  have high := hb.trans (dest_le A b d qs).1
  refine ⟨(f _ (free_port high (by decide))).trans h.base,
    (f _ (free_port high (by decide))).trans h.count, wordsAt_frame h.table f ?_⟩
  apply Finset.disjoint_left.mpr
  intro i hi mem
  rw [mem_rg, GridRAM.pack_length] at mem
  exact away high (by unfold dest; omega) hi

def coldRead (u : Memory) : List ℚ :=
  (List.range (u 123).toNat).map (pairValue u (u 122).toNat)

theorem Saved.decode (h : Saved A b d qs u) :
    coldRead u = (qs.map GridSolve.decode).filter (GridSolve.allowed A d) := by
  rw [coldRead, h.base, h.count, Int.toNat_natCast, Int.toNat_natCast, read_pack h.table, ordered]

theorem switch_exact (l : Layout a p b n qs.length)
    (cap : b+2*qs.length ≤ W.hi) (dep : e ≤ W.hi)
    (h : Result a C A p b d qs u) (hot : u 121 = (e : ℤ)) :
    Exact W (block switchOps) u 4 switchWrites
      (fun v => Input a C p (dest A b d qs) e qs v ∧ Saved A b d qs v) := by
  have high := l.high
  have wb := CenterRAM.addrWord (W := W) (show b ≤ W.hi by omega)
  have we := CenterRAM.addrWord dep
  have len := length_le A d qs
  have wc := CenterRAM.addrWord (W := W) (show (accepted A d qs).length ≤ W.hi by omega)
  have wr : writesIn switchWrites switchOps u := by
    simp [switchOps, writesIn, Named.Op.lower, writeAddress, switchWrites]
  have f := evalBlock_frame wr
  apply Exact.of_block switchOps _ wr
  · have keep (i : ℕ) (hi : 257 ≤ i) : evalBlock switchOps u i = u i :=
      f i (by simp [switchWrites]; omega)
    have src := h.src
    have ca := l.cacheHigh
    refine ⟨⟨⟨(f _ (by decide)).trans src.rank, (f _ (by decide)).trans src.base,
      ⟨fun i j => (keep _ ?_).trans (src.resident.entries i j),
        fun i => (keep _ ?_).trans (src.resident.target i),
        fun i => (keep _ ?_).trans (src.resident.diag i),
        fun i => (keep _ ?_).trans (src.resident.prev i),
        (keep _ ?_).trans src.resident.den, src.resident.positive⟩,
      fun i => (keep _ (l.gridHigh.trans (Nat.le_add_right ..))).trans (src.table i)⟩,
      ⟨(f _ (by decide)).trans h.ports.grid, (f _ (by decide)).trans h.ports.size, ?_⟩,
      (f _ (by decide)).trans h.frontier⟩, ?_, ?_,
      fun i => (keep _ (high.trans (Nat.le_add_right ..))).trans (h.table i)⟩
    all_goals first
      | solve | simp only [CacheRAM.denominator, CacheRAM.predecessors, CacheRAM.diagonals,
          CacheRAM.targets]; omega
      | omega
      | simp [switchOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, hot, h.start, h.count]
  · simp [switchOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.start, h.count, hot]
    omega

#print axioms dual
#print axioms dualProgram
#print axioms dual_checked
#print axioms switch_exact

end CVPRelease.GridFilter
