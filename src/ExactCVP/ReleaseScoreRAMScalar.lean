import ExactCVP.ReleaseScoreRAMRows

/-! # Return the sum of the squared residuals in 220 -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open Chunks (blockLog indirect)

variable {W : Window} {s y : Memory} {p q r m n w : ℕ}
  {X : IntTable m n} {v : Fin m → ℤ} {z : Fin n → ℤ}

def residualLog (q : ℕ) (v : Fin m → ℤ) (i : Fin m) : Log :=
  [none, some (.read (q+i.val) (v i)), none, none, none]

def rowLog (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) (i : Fin m) : Log :=
  [none,none,none] ++ (dotLog (p+i.val*n) r (X i) z ++ residualLog q v i)

def coreLog (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) : Log :=
  [none,none,none] ++ loopLog (rowLog p q r X v z) m le_rfl

def scoreLog (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) : Log :=
  [none,none] ++ coreLog p q r X v z

theorem rowLog_length (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) (i : Fin m) :
    (rowLog p q r X v z i).length = rowTicks n := by
  rw [rowLog, List.length_append, List.length_append, dotLog_length]
  rfl

theorem coreLog_length (p q r : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ) :
    (coreLog p q r X v z).length = coreTicks m n := by
  rw [coreLog, List.length_append, loopLog_length (rowLog_length p q r X v z)]
  rfl

theorem residual_exact (i : Fin m) (lay : Layout W p q r m n) (h : Ready p q r X v z s)
    (live : RowLive n i.val (tailSum (square X v z) (i.val+1)) s)
    (value : s 22 = dot (X i) z) (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ a, Traced W (block residualOps) s a 5 coreWrites (residualLog q v i) ∧
      RowInv p q r X v z i.val a := by
  have room := lay.room
  have := lay.vHigh
  have := lay.vEnd
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wa : bits ((q : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have addr : ((q : ℤ)+i.val).toNat = q + i.val := by omega
  have ne : q + i.val ≠ 29 := by omega
  have sum := (tail_bits (square_bits hx hv hz) (i.val+1)).trans wide
  have sq := square_bits hx hv hz i
  rw [square, pow_two] at sq
  have diff := residual_bits hx hv hz i
  have prod := dot_bits (hx i) hz
  have target := hv i
  have safe : safeBlock W residualOps s := by
    simp [residualOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.target, live.count, live.sum, value, addr, ne,
      h.vs i, wq, wi, wa, sum]
    unfold scoreWidth at wide
    have : w ≤ dotWidth w n := by unfold dotWidth; omega
    omega
  have writes : writesIn coreWrites residualOps s := by
    simp [residualOps, writesIn, Named.Op.lower, Op.writeAddress, mem_coreWrites]
  have path := ExactRun.ofBlock residualOps safe writes
  refine ⟨_, ⟨path, rfl, ?_⟩, h.keep lay path.frame, ?_⟩
  · apply Observed.ops _ (by simp [residualOps, Named.Op.lower])
    simp [residualOps, residualLog, blockLog, Named.Op.lower, Op.instruction, Op.eval, indirect,
      Finsupp.update_apply, h.target, live.count, addr, ne, h.vs i]
  · rw [tail_step]
    constructor <;> simp [residualOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      h.target, live.count, live.stride, live.sum, value, addr, ne, h.vs i, square, pow_two]

theorem row_step (i : Fin m) (lay : Layout W p q r m n) (h : RowInv p q r X v z (i.val+1) s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ a, Traced W rowBody s a (rowTicks n) coreWrites (rowLog p q r X v z i) ∧
      RowInv p q r X v z i.val a := by
  obtain ⟨a, prep, live, input⟩ := row_address i lay h
  obtain ⟨b, path, value⟩ := dot_exact (lay.row i) input (hx i) hz (by unfold scoreWidth at wide; omega)
  have now : RowLive n i.val (tailSum (square X v z) (i.val+1)) b :=
    ⟨(path.frame 202 (by decide)).trans live.stride, (path.frame 26 (by decide)).trans live.count,
     (path.frame 220 (by decide)).trans live.sum⟩
  have call := path.enlarge (show Edge.edgeWrites ⊆ coreWrites from Finset.subset_union_left)
  have ready := h.1.keep lay (prep.frame.trans call.frame)
  obtain ⟨c, last, next⟩ := residual_exact i lay ready now value hx hv hz wide
  exact ⟨c, prep.seq (call.seq last), next⟩

theorem core_exact (lay : Layout W p q r m n) (h : Ready p q r X v z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ a, Traced W coreText s a (coreTicks m n) coreWrites (coreLog p q r X v z) ∧
      a 220 = score X v z ∧ a 26 = 0 ∧ a ctl = 1 := by
  obtain ⟨a, init, first⟩ := start_exact lay h
  have hm : m ≤ W.hi := (Nat.le_add_left ..).trans lay.vEnd
  obtain ⟨b, loop, done, ctrl⟩ := Traced.countdown (reg := 26) (b := rowBody)
    (I := RowInv p q r X v z) (E := coreWrites) lay.room (by decide) hm (rowLog_length p q r X v z)
    (fun _ _ inv => inv.2.count) (fun _ _ inv => inv.control lay)
    (fun i _ inv => row_step i lay inv hx hv hz wide) first
  exact ⟨b, init.seq loop, done.2.sum.trans (tail_end _), by simpa using done.2.count, ctrl⟩

structure Scored (p q r w : ℕ) (X : IntTable m n) (v : Fin m → ℤ) (z : Fin n → ℤ)
    (s : Memory) : Prop where
  input : ScoreInput p q r X v z s
  value : s 220 = score X v z
  bound : bits (s 220) ≤ scoreWidth w m n
  done : s 26 = 0
  control : s ctl = 1

/-- Even when m or n vanishes, the accumulator is initialized by the text.
No condition is imposed on the contents of any working register. -/
theorem score_exact (lay : Layout W p q r m n) (h : ScoreInput p q r X v z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    ∃ a, Traced W scoreText s a (scoreTicks m n) scoreWrites (scoreLog p q r X v z) ∧
      Scored p q r w X v z a := by
  obtain ⟨a, init, first⟩ := single_exact lay h
  obtain ⟨b, call, value, done, ctrl⟩ := core_exact lay first hx hv hz wide
  have path := init.seq (call.enlarge core_sub)
  exact ⟨b, path, h.keep lay path.frame, value, by rw [value]; exact score_bits hx hv hz, done, ctrl⟩

theorem score_run (lay : Layout W p q r m n) (h : ScoreInput p q r X v z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width) :
    Runs W scoreText s (scoreTicks m n) scoreWrites (Scored p q r w X v z) := by
  obtain ⟨_, path, result⟩ := score_exact lay h hx hv hz wide
  exact path.runs result

theorem score_placed (lay : Layout W p q r m n) (h : ScoreInput p q r X v z s)
    (hx : FitsTable w X) (hv : Fits w v) (hz : Fits w z)
    (wide : scoreWidth w m n ≤ (W.env 0).width)
    (P : Program) (a : State) (mem : a.mem = s) (live : a.halted = false)
    (code : At P a.pc (scoreProgram a.pc)) (L : ℕ) (limit : a.pc + 33 ≤ L) :
    ∃ b : State, b.pc = a.pc + 33 ∧ b.halted = false ∧ Scored p q r w X v z b.mem ∧
      Span W L P a b (scoreTicks m n) ∧ b.time ≤ a.time + W.unit L * scoreTicks m n ∧
      WritePrefix P a (scoreTicks m n) scoreWrites ∧
      ∀ k ≤ scoreTicks m n, ∀ c ∈ (run P k a).support, SameOutside scoreWrites s c.mem := by
  obtain ⟨_, path, result⟩ := score_exact lay h hx hv hz wide
  exact path.placed (post := Scored p q r w X v z) result P a mem live code L limit

#print axioms score_exact
#print axioms score_run
#print axioms score_placed

end CVPRelease.ScoreRAM
