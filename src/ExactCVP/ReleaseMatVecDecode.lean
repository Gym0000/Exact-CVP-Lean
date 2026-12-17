import ExactCVP.ReleaseMatVecNormalize

/-! # The full decoder, including normalization, and the raw specialization -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix
open GDD.External.SD16
open NetTape (Call Plan)

open RSA.Machine.Primitives (coinFree)
open Chunks (indirect)

variable {W : Window} {s : Memory} {p q r m n w : ℕ} {a : ℤ}
  {c : Call m n} {x : Vec n} {ok : Bool}

/-- This is the exact difference between the two arithmetic contracts. -/
theorem raw_eq_decode_iff (c : Call m n) (x : Vec n) :
    product c.multiplier c.change x = c.decode x ↔
      c.multiplier = 0 ∨ c.change *ᵥ x = coreCoords (c.change *ᵥ x) := by
  rw [NetTape.Call.decode, Forced.computeDecode_eq, Forced.decode]
  constructor
  · intro h
    by_cases hz : c.multiplier = 0
    · exact .inl hz
    exact .inr (funext fun i => mul_left_cancel₀ hz (congrFun h i))
  · rintro (h | h)
    · funext i
      simp [product, Forced.scale, h]
    · exact congrArg (Forced.scale c.multiplier) h

/-- When the image is already canonical or the scale vanishes, the short
product text alone realizes the complete decoder. -/
theorem raw_decode_run (lay : Layout W p q r n n)
    (args : Args p q r n n c.multiplier true s) (h : Inputs p q w c.change x s)
    (ha : bits c.multiplier ≤ w) (hw : 3*w ≤ W.width)
    (canonical : c.multiplier = 0 ∨ c.change *ᵥ x = coreCoords (c.change *ᵥ x)) :
    Runs W rawText s (ticks n n) (writes r n) (fun u => RowAt u r (c.decode x)) := by
  obtain ⟨_, path, out, _⟩ := raw_exact lay args h ha hw
  rw [(raw_eq_decode_iff c x).mpr canonical] at out
  exact path.runs out

def guardOps : Ops := [.mul ⟨29, by decide⟩ ⟨216, by decide⟩ ⟨216, by decide⟩]
def resetOps : Ops := [.const ⟨29, by decide⟩ 0]
def decoderBody : Text := .seq normalizeText (block resetOps)
def guardText : Text := .seq (block guardOps) (.whilePos ⟨29, by decide⟩ decoderBody)

/-- The product is formed before taking the gcd. The signed multiplier is
applied only after normalization. Rejection skips the entire second phase. -/
def decodeText : Text := .seq imageText guardText

def decodeProgram (pc : ℕ) : Program := fragment ctl (lowered decodeText) pc

theorem decode_clean : coinFree (lowered decodeText) = true := rfl
theorem decode_size : (lowered decodeText).size = 96 := rfl
theorem decodeProgram_length (pc : ℕ) : (decodeProgram pc).length = 96 := by
  rw [decodeProgram, LinftySVP.Algorithm.Structured.fragment_length, decode_size]

/-- Executable form of the magnitude bit count used by the decoder budget. -/
def magnitudeBits (n : ℕ) := if n = 0 then 0 else n.log2 + 1

theorem magnitudeBits_eq (n : ℕ) : magnitudeBits n = n.size := by
  by_cases hn : n = 0
  · subst n
    rfl
  have h (k : ℕ) : k ≤ n.log2 ↔ k < n.size := by
    rw [Nat.le_log2 hn, ← not_le, Nat.size_le, not_lt]
  unfold magnitudeBits
  rw [ite_eq_right hn]
  have lower := (h n.log2).mp le_rfl
  have upper := (h (n.log2+1)).not.mp (by omega)
  omega

def decodeTicks (n w : ℕ) := ticks n n + (normTicks n (2*w + magnitudeBits n) + 8)

theorem decodeTicks_eq (n w : ℕ) :
    decodeTicks n w = ticks n n + (normTicks n (sumWidth w n) + 8) := by
  rw [decodeTicks, magnitudeBits_eq, sumWidth]

theorem decode_rate (n w : ℕ) :
    decodeTicks n w = 10*n*n + 66*n + 35 + 24*w + 12*n.size := by
  rw [decodeTicks_eq]
  unfold normTicks sumWidth
  rw [(rate n n).1]
  ring

theorem guard_exact (room : 256 < W.hi) (flag : s 216 = if ok then 1 else 0) :
    ∃ u, ExactRun W (block guardOps) s u 1 controlWrites ∧ u 29 = if ok then 1 else 0 := by
  have h1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have h0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W guardOps s := by
    cases ok <;> simp [guardOps, safeBlock, safeOp, Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, operands, memoryAddresses, flag, h1, h0] <;> omega
  have wr : writesIn controlWrites guardOps s := by
    simp [guardOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_controlWrites]
  refine ⟨_, ExactRun.ofBlock guardOps safe wr, ?_⟩
  cases ok <;> simp [guardOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, flag]

theorem reset_exact (s : Memory) (room : 256 < W.hi) :
    ∃ u, ExactRun W (block resetOps) s u 1 controlWrites ∧ u 29 = 0 := by
  have safe : safeBlock W resetOps s := by
    have wz : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
    simp [resetOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      operands, memoryAddresses, wz]
    omega
  have wr : writesIn controlWrites resetOps s := by
    simp [resetOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_controlWrites]
  refine ⟨_, ExactRun.ofBlock resetOps safe wr, ?_⟩
  simp [resetOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval]

/-- An arbitrary integer matrix and an arbitrary signed reply are sufficient.
No hypothesis about primitivity, rank or shortestness enters the execution. -/
theorem decode_path (lay : Layout W p q r n n)
    (args : Args p q r n n c.multiplier true s) (h : Inputs p q w c.change x s)
    (ha : bits c.multiplier ≤ w) (hw : 3*w ≤ W.width) :
    ∃ u k, ExactRun W decodeText s u k (writes r n) ∧ k ≤ decodeTicks n w ∧
      RowAt u r (c.decode x) ∧ Fits (outWidth w n) (c.decode x) := by
  obtain ⟨t, image, data, _⟩ := image_exact lay args h hw
  have desc := (lay.preserved image.frame).1
  obtain ⟨v, guard, test⟩ := guard_exact lay.room
    ((desc 216 (by decide) (by decide)).trans args.flag)
  have keep (j : ℕ) (lo : 210 ≤ j) (hi : j ≤ 255) :=
    (guard.frame j (by rw [mem_controlWrites]; omega)).trans (desc j lo hi)
  have wide := lay.width hw
  have width : w+sumWidth w n ≤ (W.env 0).width := by
    unfold sumWidth
    unfold outWidth at wide
    omega
  obtain ⟨z, l, norm, cost, row, bound⟩ := normalize_exact lay
    ((keep 210 (by decide) (by decide)).trans args.rows)
    ((keep 214 (by decide) (by decide)).trans args.dest)
    ((keep 215 (by decide) (by decide)).trans args.factor)
    (keep_row lay.outputHigh data guard.frame) (image_bits h.matrixBits h.vectorBits) ha width
  obtain ⟨u, last, off⟩ := reset_exact z lay.room
  have on : 0 < v 29 := by rw [test]; decide
  have wt : bits (v 29) ≤ (W.env 0).width := by
    rw [test]
    exact address_word (i := 1) (by have := lay.room; omega)
  have tail := once (r := 29) lay.room (loop_ctrl r n) on wt
    (norm.seq (last.enlarge Finset.subset_union_left)) off
  have path := image.seq (((guard.enlarge Finset.subset_union_left).seq tail).enlarge (loop_sub r n))
  rw [NetTape.Call.decode, Forced.computeDecode_eq, Forced.decode]
  refine ⟨_, _, path, by rw [decodeTicks_eq]; omega, ?_, ?_⟩
  · exact keep_row lay.outputHigh row (last.frame.update (by decide) 1)
  · rw [show outWidth w n = w+sumWidth w n by unfold outWidth sumWidth; omega]
    exact bound

theorem decode_run (lay : Layout W p q r n n)
    (args : Args p q r n n c.multiplier true s) (h : Inputs p q w c.change x s)
    (ha : bits c.multiplier ≤ w) (hw : 3*w ≤ W.width) :
    Runs W decodeText s (decodeTicks n w) (writes r n) (fun u => RowAt u r (c.decode x)) := by
  obtain ⟨u, k, path, cost, row, _⟩ := decode_path lay args h ha hw
  exact ⟨u, k, path.steps, cost, row, path.frame, path.writes⟩

#print axioms decodeText
#print axioms decodeProgram
#print axioms decodeTicks
#print axioms raw_eq_decode_iff
#print axioms raw_decode_run
#print axioms decode_run

end CVPRelease.MatVec
