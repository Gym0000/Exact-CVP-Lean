import ExactCVP.ReleaseDistinctOrder

/-!
# Fixed text for the scan

Registers 200, 201, 202 hold the same key pointer, ID pointer and row count
used by the sort. Register 204 points to the fresh output range. Register 22
counts emitted words. The scratch registers are initialized by the scan.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Distinct

variable {w : Window} {u src ids out k : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {p : Option ℕ} {i : Fin u}

/-- The two read ranges need only be separate from the output for this pass. -/
structure Layout (w : Window) (src ids out : ℕ) (f : Fin u → ℕ) : Prop where
  table : Radix.Separate w src out u
  stream : Radix.Separate w ids out u
  high : 256 < out
  bound : out + u ≤ w.hi
  width : ∀ i, (f i).size ≤ (w.env 0).width

theorem Layout.room (h : Layout w src ids out f) : 256 < w.hi :=
  h.high.trans_le ((Nat.le_add_right ..).trans h.bound)

theorem Layout.count (h : Layout w src ids out f) : u ≤ w.hi :=
  (Nat.le_add_left ..).trans h.bound

structure Args (m : Memory) (src ids out u : ℕ) : Prop where
  source : m 200 = (src : ℤ)
  stream : m 201 = (ids : ℤ)
  rows : m 202 = (u : ℤ)
  dest : m 204 = (out : ℤ)

def initOps : Ops := [.const r[22] 0, .const r[26] (-1), .const r[29] 0]

/-- Two indirect loads. The key itself is never used as an address. -/
def readOps : Ops :=
  [.add r[24] r[201] r[20], .load r[24] r[24],
   .add r[25] r[200] r[24], .load r[25] r[25]]

/-- On the first row the guard is 0 - (-1). Subsequently it is the
difference of two sorted keys. No key needs an extra bit of headroom. -/
def compareOps : Ops :=
  [.mul r[27] r[25] r[29], .sub r[27] r[27] r[26],
   .const r[29] 1, .mul r[26] r[25] r[29]]

def emitOps : Ops :=
  [.add r[28] r[204] r[22], .store r[28] r[24],
   .add r[22] r[22] r[23], .const r[27] 0]

def visit : Text :=
  .seq (block readOps) (.seq (block compareOps) (.whilePos r[27] (block emitOps)))

def scan : Text := .seq (block initOps) (Radix.sweep visit)

theorem scan_clean : coinFree (lowered scan) = true := rfl

/-- Both the intermediate and final write bounds include the control cell. -/
def scanWrites (out u : ℕ) := Radix.passWrites out u

theorem mem_scanWrites {a : ℕ} : a ∈ scanWrites out u ↔
    (20 ≤ a ∧ a < 30) ∨ a = 256 ∨ (out ≤ a ∧ a < out + u) := by
  simp only [scanWrites, Radix.passWrites, Radix.motion, Radix.inner, Radix.auxRegs,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, mem_rg, show ctl = 256 from rfl]
  omega

def savedKey : Option ℕ → ℤ
  | none => -1
  | some c => c

def mask : Option ℕ → ℤ
  | none => 0
  | some _ => 1

def Prev (p : Option ℕ) (m : Memory) := m 26 = savedKey p ∧ m 29 = mask p

def gap (p : Option ℕ) (c : ℕ) : ℤ := (c : ℤ) * mask p - savedKey p

theorem gap_spec {c : ℕ} (le : ∀ d, p = some d → d ≤ c)
    (room : 256 < w.hi) (wc : c.size ≤ (w.env 0).width) :
    (0 < gap p c ↔ p ≠ some c) ∧ bits (gap p c) ≤ (w.env 0).width := by
  cases p with
  | none =>
    have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
    simp [gap, mask, savedKey, w1]
  | some d =>
    have hd := le d rfl
    simp only [gap, mask, savedKey, mul_one, ne_eq, Option.some.injEq]
    refine ⟨by omega, ?_⟩
    rw [← Int.natCast_sub hd]
    exact (Nat.size_le_size (Nat.sub_le c d)).trans wc

theorem init_run (room : 256 < w.hi) :
    Runs w (block initOps) m 3 {22,26,29} (fun v => v 22 = 0 ∧ Prev none v) := by
  have wn : bits (-1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, memoryAddresses,
      operands, wn, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [initOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, Prev, savedKey, mask]

theorem read_run (lay : Layout w src ids out f) (args : Args m src ids out u)
    (keys : KeysAt m src f) (hk : k < u) (idx : m 20 = (k : ℤ))
    (word : m (ids+k) = (i.val : ℤ)) :
    Runs w (block readOps) m 4 {24,25}
      (fun v => v 24 = (i.val : ℤ) ∧ v 25 = (f i : ℤ)) := by
  have room := lay.room
  have sl := lay.table.high
  have sh := lay.table.bound
  have il := lay.stream.high
  have ih := lay.stream.bound
  have ip : ((ids : ℤ)+(k : ℤ)).toNat = ids+k := by omega
  have sp : ((src : ℤ)+(i.val : ℤ)).toNat = src+i.val := by omega
  have ne : ids+k ≠ 24 := by omega
  have ns : src+i.val ≠ 24 := by omega
  have nt : src+i.val ≠ 25 := by omega
  have wi : addressBits ids ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have ws : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have wv : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wp : bits ((ids : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := ids+k) (by omega)
  have wq : bits ((src : ℤ)+(i.val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := src+i.val) (by omega)
  have wf : addressBits (f i) ≤ (w.env 0).width := lay.width i
  apply Runs.block
  · simp [readOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, args.source, args.stream, idx,
      ip, sp, ne, ns, nt, word, keys i, wi, wk, ws, wv, wp, wq, wf]
    omega
  · simp [readOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [readOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, args.source,
      args.stream, idx, ip, sp, ne, ns, nt, word, keys i]

theorem compare_run {c : ℕ} (room : 256 < w.hi)
    (wc : c.size ≤ (w.env 0).width) (le : ∀ d, p = some d → d ≤ c)
    (prev : Prev p m) (key : m 25 = (c : ℤ)) :
    Runs w (block compareOps) m 4 {26,27,29}
      (fun v => Prev (some c) v ∧ v 27 = gap p c) := by
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wn : bits (-1 : ℤ) ≤ (w.env 0).width := w1
  have wk : addressBits c ≤ (w.env 0).width := wc
  have wm : bits (mask p) ≤ (w.env 0).width := by
    cases p
    · exact Nat.zero_le _
    · exact w1
  have wp : bits (savedKey p) ≤ (w.env 0).width := by
    cases p with
    | none => exact wn
    | some d => exact (Nat.size_le_size (le d rfl)).trans wc
  have wmulk : bits ((c : ℤ) * mask p) ≤ (w.env 0).width := by
    cases p <;> simp [mask, wk, show bits (0 : ℤ) = 0 from rfl]
  apply Runs.block
  · simp [compareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, key, prev.1, prev.2, wk, w1, wm, wp, wmulk]
    omega
  · simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, key,
      prev.1, prev.2, Prev, savedKey, mask, gap]

end CVPRelease.Distinct
