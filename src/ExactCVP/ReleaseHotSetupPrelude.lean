import ExactCVP.ReleaseHotSetupLayout

/-! # Register-only allocation from the original four controller ports -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

def startOps : Ops :=
  [.const r[20] 0, .const r[21] 2, .add r[200] r[212] r[20],
   .add r[201] r[240] r[20], .add r[207] r[241] r[20],
   .add r[217] r[239] r[20], .add r[202] r[239] r[21]]

def targetOps : Ops :=
  [.mul r[22] r[241] r[240], .add r[23] r[22] r[22],
   .add r[203] r[202] r[23]]

def allocateOps : Ops :=
  [.add r[24] r[241] r[241], .add r[204] r[212] r[240],
   .add r[205] r[204] r[24], .add r[213] r[205] r[24],
   .add r[213] r[213] r[21], .add r[218] r[213] r[20]]

def allocate : Text := .seq (block startOps) (.seq (block targetOps) (block allocateOps))
def allocRegs : Finset ℕ := rg 20 5 ∪ {200,201,202,203,204,205,207,213,217,218}

theorem alloc_size : (lowered allocate).size = 16 := rfl
theorem alloc_clean : coinFree (lowered allocate) = true := rfl

structure Prepared (p F m n : ℕ) (s : Memory) : Prop where
  regs : WarmTargets.Regs s (bases p F m n) n m
  free : s 213 = (shift F m n : ℤ)
  original : s 217 = (p : ℤ)
  lift : s 218 = (shift F m n : ℤ)

variable {W : Window} {p F m n b : ℕ} {s : Memory} {B : Basis m n} {t : Fin m → ℚ}

/-- Bounds used only in the proof of instruction prices. -/
structure Room (W : Window) (p F m n : ℕ) : Prop where
  low : 265 ≤ F
  base : p ≤ F
  top : finish F m n ≤ W.hi

theorem Room.span (h : Room W p F m n) :
    F + 2*n + 4*m + 9*(m*n+m) + 4 + 2*(n*n+3*n+1) ≤ W.hi := by
  rw [← finish_eq]; exact h.top

structure Start (p F m n : ℕ) (s : Memory) : Prop where
  zero : s 20 = 0
  two : s 21 = 2
  tape : s 200 = (F : ℤ)
  len : s 201 = (n : ℤ)
  count : s 207 = (m : ℤ)
  old : s 217 = (p : ℤ)
  mat : s 202 = ((p+2 : ℕ) : ℤ)

theorem start_exact (h : Room W p F m n) (input : Ports p F m n s) :
    ∃ u, ExactRun W (block startOps) s u 7 allocRegs ∧ Start p F m n u := by
  have := h.span
  have := h.low
  have := h.base
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wf : addressBits F ≤ (W.env 0).width := address_word (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have two : bits (2:ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, input.free, input.cols, input.rows, input.base,
      wp, wf, wn, wm, two]
    omega
  have wr : writesIn allocRegs startOps s := by
    simp [startOps, writesIn, Named.Op.lower, writeAddress, allocRegs, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    input.free, input.cols, input.rows, input.base]

theorem target_exact (h : Room W p F m n) (input : Ports p F m n s)
    (a : Start p F m n s) :
    ∃ u, ExactRun W (block targetOps) s u 3 {22,23,203} ∧
      u 203 = ((p+2+2*(m*n) : ℕ) : ℤ) ∧ u 22 = ((m*n : ℕ) : ℤ) := by
  have := h.span
  have := h.low
  have := h.base
  have wp : bits (s 202) ≤ (W.env 0).width := by rw [a.mat]; exact address_word (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have wx : bits ((m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]; exact address_word (by omega)
  have wd : bits ((m : ℤ)*n + (m : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have safe : safeBlock W targetOps s := by
    simp [targetOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, input.cols, input.rows, wp, wn, wm, wx, wd]
    omega
  have wr : writesIn {22,23,203} targetOps s := by
    simp [targetOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [targetOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, input.cols,
    input.rows, a.mat, two_mul]

theorem slots_exact (h : Room W p F m n) (input : Ports p F m n s)
    (zero : s 20 = 0) (two : s 21 = 2) :
    ∃ u, ExactRun W (block allocateOps) s u 6 {24,204,205,213,218} ∧
      u 204 = ((F+n : ℕ) : ℤ) ∧ u 205 = ((F+n+2*m : ℕ) : ℤ) ∧
      u 213 = (shift F m n : ℤ) ∧ u 218 = (shift F m n : ℤ) := by
  have := h.span
  have := h.low
  have wf : addressBits F ≤ (W.env 0).width := address_word (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have wt : bits (2:ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have wd : bits ((m : ℤ)+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact address_word (by omega)
  have wl : bits ((F : ℤ)+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact address_word (by omega)
  have wr : bits ((F : ℤ)+n+(m+m : ℤ)) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]; exact address_word (by omega)
  have we : bits ((F : ℤ)+n+(m+m : ℤ)+(m+m : ℤ)) ≤ (W.env 0).width := by
    simp only [← Nat.cast_add]; exact address_word (by omega)
  have ws : bits ((F : ℤ)+n+(m+m : ℤ)+(m+m : ℤ)+2) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := F+n+(m+m)+(m+m)+2) (by omega)
  have safe : safeBlock W allocateOps s := by
    simp [allocateOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, input.free, input.cols, input.rows, zero, two,
      wf, wm, wn, wt, wd, wl, wr, we, ws]
    omega
  have out : writesIn {24,204,205,213,218} allocateOps s := by
    simp [allocateOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe out, ?_⟩
  simp [allocateOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, shift, input.free,
    input.cols, input.rows, zero, two, two_mul]

theorem allocate_exact (h : Room W p F m n) (input : Ports p F m n s) :
    ∃ u, ExactRun W allocate s u 16 allocRegs ∧ Prepared p F m n u ∧
      u 22 = ((m*n : ℕ) : ℤ) := by
  obtain ⟨x, first, a⟩ := start_exact h input
  have ports : Ports p F m n x :=
    ⟨(first.frame _ (by decide)).trans input.base, (first.frame _ (by decide)).trans input.cols,
      (first.frame _ (by decide)).trans input.rows, (first.frame _ (by decide)).trans input.free⟩
  obtain ⟨y, middle, target, size⟩ := target_exact h ports a
  have old : Ports p F m n y :=
    ⟨(middle.frame _ (by decide)).trans ports.base, (middle.frame _ (by decide)).trans ports.cols,
      (middle.frame _ (by decide)).trans ports.rows, (middle.frame _ (by decide)).trans ports.free⟩
  obtain ⟨z, last, left, right, free, lift⟩ := slots_exact h old
    ((middle.frame _ (by decide)).trans a.zero) ((middle.frame _ (by decide)).trans a.two)
  have keep := middle.frame.union_trans last.frame
  exact ⟨z, first.seq ((middle.enlarge (by decide)).seq (last.enlarge (by decide))),
    ⟨⟨⟨(keep _ (by decide)).trans a.tape, (keep _ (by decide)).trans a.len⟩,
      (keep _ (by decide)).trans a.mat, (last.frame _ (by decide)).trans target,
      left, right, (keep _ (by decide)).trans a.count⟩, free,
      (keep _ (by decide)).trans a.old, lift⟩, (last.frame _ (by decide)).trans size⟩

theorem allocate_runs (h : Room W p F m n) (input : Ports p F m n s) :
    Runs W allocate s 16 allocRegs (Prepared p F m n) ∧ PrefixIn allocate s 16 allocRegs := by
  obtain ⟨_, path, data, _⟩ := allocate_exact h input
  exact ⟨path.runs data, path.writes⟩

#print axioms allocate
#print axioms allocate_runs
end CVPRelease.HotSetup
