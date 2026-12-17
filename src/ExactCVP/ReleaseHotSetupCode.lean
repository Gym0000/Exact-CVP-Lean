import ExactCVP.ReleaseHotSetupPointers
import ExactCVP.ReleaseHotSetupLoop

/-! # The actual image, the sampler split, and a shared accounting window -/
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

open WarmClear.Caches (trialText both bothTicks)

def prelude : Text := .seq allocate describe
def restoreOps : Ops :=
  [.const r[20] 0, .add r[239] r[217] r[20], .add r[240] r[201] r[20],
   .add r[241] r[209] r[20], .add r[212] r[213] r[20]]
/-- The movement rows begin immediately after the original canonical score
layout. Reconstruct their base even when the Gram kernel has reused 224. -/
def movementOps : Ops :=
  [.mul r[22] r[241] r[240], .add r[22] r[22] r[241], .const r[21] 3,
   .mul r[22] r[21] r[22], .const r[21] 2, .add r[22] r[21] r[22],
   .add r[22] r[22] r[241], .add r[224] r[239] r[22]]

def restore : Text := .seq (block restoreOps) (block movementOps)

/-- Both choices are fixed texts. The Boolean is a compile-time choice only. -/
def body (cached : Bool) : Text := if cached then trialText else WarmClear.sampled
def programText (cached : Bool) : Text := .seq prelude (.seq (body cached) restore)
def text := programText true
def sampled := programText false
def code (pc : ℕ) := image text pc
def sampledCode (pc : ℕ) := image sampled pc

def head : Text := .seq prelude WarmClear.save
def extra (cached : Bool) : Text := if cached then both else .skip
def suffix (cached : Bool) : Text :=
  .seq WarmTargets.targets (.seq WarmClear.text (.seq (extra cached) restore))

def length (cached : Bool) := if cached then 820 else 465
def tailSize (cached : Bool) := if cached then 772 else 417
def cursor (cached : Bool) (F m n : ℕ) := if cached then finish F m n else stop F m n
def extraTicks (cached : Bool) (m n : ℕ) := if cached then bothTicks m n else 0
def tailTicks (cached : Bool) (m n b : ℕ) :=
  WarmTargets.ticks m n b + (WarmClear.ticks m n + (extraTicks cached m n + 13))
def ticks (cached : Bool) (m n b : ℕ) :=
  33 + TapeRAM.tapeTicks n + tailTicks cached m n b

theorem head_size : (lowered head).size = 33 := rfl
theorem head_clean : coinFree (lowered head) = true := rfl
theorem tail_size (c : Bool) : (lowered (suffix c)).size = tailSize c := by cases c <;> rfl
theorem tail_clean (c : Bool) : coinFree (lowered (suffix c)) = true := by cases c <;> rfl
theorem size (c : Bool) : (lowered (programText c)).size = length c := by cases c <;> rfl
theorem code_length (pc : ℕ) : (code pc).length = 820 := (LinftySVP.Algorithm.Structured.fragment_length ..).trans (size true)
theorem sampled_length (pc : ℕ) : (sampledCode pc).length = 465 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans (size false)

theorem seq_image (a b : Text) (pc : ℕ) :
    image (.seq a b) pc = image a pc ++ image b (pc+(lowered a).size) :=
  fragment_seq ..

theorem seq_size (a b : Text) :
    (lowered (.seq a b : Text)).size = (lowered a).size + (lowered b).size := rfl

/-- Rebracket the installed instructions at the unique random fragment. -/
theorem regroup (c : Bool) (pc : ℕ) :
    image (programText c) pc = image (.seq head (.seq TapeRAM.tapeText (suffix c))) pc := by
  cases c <;>
    simp only [programText, body, head, suffix, extra, Bool.false_eq_true, ↓reduceIte,
      trialText, WarmClear.sampled, WarmTargets.sampled, seq_image, seq_size,
      List.append_assoc, Nat.add_assoc]
  rfl

def cells (m n : ℕ) := 2*n + 4*m + 9*(m*n+m) + 4 + 2*(n*n+3*n+1)

theorem finish_add (F m n : ℕ) : finish F m n = F + cells m n := by
  rw [finish_eq, cells]; omega

/-- Only a conservative bound on the Gram input is needed. This eliminates
the maximum in the denominator library's work width. -/
def width (m n b : ℕ) :=
  WarmTargets.width n b + WarmClear.width m n b +
    3*GramActual.field m n (WarmClear.width m n b)

def window (F m n b : ℕ) : Window := ⟨258, finish F m n, width m n b, by decide⟩

theorem cache_width (F m n b : ℕ) :
    (WarmClear.Caches.cacheWindow (shift F m n) m n b).width ≤ (window F m n b).width := by
  have mag : WarmClear.Caches.mag m n b ≤ WarmClear.width m n b := by
    rw [WarmClear.Caches.mag, DenomRAM.workBits, WarmClear.width, Nat.succ_mul]
    apply max_le
    · have h : 1 ≤ WarmTargets.width n b := by unfold WarmTargets.width; omega
      omega
    · omega
  apply le_trans _ (Nat.le_add_left (3*GramActual.field m n (WarmClear.width m n b)) _)
  change 3*GramActual.field m n (WarmClear.Caches.mag m n b) ≤ _
  unfold GramActual.field
  gcongr

def scratch : Finset ℕ := rg 20 24 ∪ rg 200 21 ∪ rg 224 18 ∪ {256}
def writes (c : Bool) (F m n : ℕ) :=
  scratch ∪ Finset.Ico F (F+n+2*m+2*m) ∪ Finset.Ico (shift F m n) (cursor c F m n)

theorem mem_scratch {i : ℕ} : i ∈ scratch ↔
    (20 ≤ i ∧ i < 44) ∨ (200 ≤ i ∧ i < 221) ∨ (224 ≤ i ∧ i < 242) ∨ i = 256 := by
  simp only [scratch, Finset.mem_union, mem_rg, Finset.mem_singleton, or_assoc]

theorem mem_writes {i F m n : ℕ} {c : Bool} : i ∈ writes c F m n ↔
    i ∈ scratch ∨ (F ≤ i ∧ i < F+n+2*m+2*m) ∨ (shift F m n ≤ i ∧ i < cursor c F m n) := by
  simp only [writes, Finset.mem_union, Finset.mem_Ico, or_assoc]

theorem cursor_bounds (c : Bool) (F m n : ℕ) :
    stop F m n ≤ cursor c F m n ∧ cursor c F m n ≤ finish F m n := by
  have := (order F m n).2.2
  cases c <;> simp [cursor, this]

theorem scratch_sub {c : Bool} {F m n : ℕ} : scratch ⊆ writes c F m n :=
  fun _ h => mem_writes.mpr (.inl h)

variable {W : Window} {p F m n f : ℕ} {s : Memory} {B : Basis m n} {t : Fin m → ℚ}

theorem Source.room_in (e : Source p F B t s) (b : ℕ) : Room (window F m n b) p F m n :=
  ⟨e.low, e.base_le, le_rfl⟩

def restored : Finset ℕ := {20,239,240,241,212,21,22,224}

theorem ports_exact (h : Room W p F m n) (ptr : Pointers p F m n s)
    (cols : s 201 = (n : ℤ)) (rows : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ))
    (top : f ≤ finish F m n) :
    ∃ u, ExactRun W (block restoreOps) s u 5 restored ∧ Ports p f m n u := by
  have := h.span
  have := h.base
  have := h.low
  have wp : bits (s 217) ≤ (W.env 0).width := by rw [ptr.original]; exact address_word (by omega)
  have wm : bits (s 209) ≤ (W.env 0).width := by rw [rows]; exact address_word (by omega)
  have wn : bits (s 201) ≤ (W.env 0).width := by rw [cols]; exact address_word (by omega)
  have wf : bits (s 213) ≤ (W.env 0).width := by rw [free]; exact address_word (top.trans h.top)
  have safe : safeBlock W restoreOps s := by
    simp [restoreOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, wp, wm, wn, wf]
    omega
  have wr : writesIn restored restoreOps s := by
    simp [restoreOps, writesIn, Named.Op.lower, writeAddress, restored]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [restoreOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    ptr.original, cols, rows, free]

theorem movement_exact (h : Room W p F m n) (arg : Ports p f m n s) :
    ∃ u, ExactRun W (block movementOps) s u 8 {21,22,224} ∧
      u 224 = (CanonRows.nextFree p m n : ℤ) := by
  have := h.span
  have := h.low
  have := h.base
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have two : bits (2:ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have three : bits (3:ℤ) ≤ (W.env 0).width := address_word (i := 3) (by omega)
  have a : bits ((m:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]; exact address_word (by omega)
  have d : bits ((m:ℤ)*n+m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have g : bits (3*((m:ℤ)*n+m)) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := 3*(m*n+m)) (by omega)
  have k : bits (2+3*((m:ℤ)*n+m)) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := 2+3*(m*n+m)) (by omega)
  have z : bits (2+3*((m:ℤ)*n+m)+m) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := 2+3*(m*n+m)+m) (by omega)
  have safe : safeBlock W movementOps s := by
    simp [movementOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, arg.base, arg.rows, arg.cols,
      wp, wm, wn, two, three, a, d, g, k, z]
    omega
  have wr : writesIn {21,22,224} movementOps s := by
    simp [movementOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [movementOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, arg.base,
    arg.rows, arg.cols, CanonRows.next_eq, CanonRows.extra]

theorem restore_exact (h : Room W p F m n) (ptr : Pointers p F m n s)
    (cols : s 201 = (n : ℤ)) (rows : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ))
    (top : f ≤ finish F m n) :
    ∃ u, ExactRun W restore s u 13 restored ∧ Ports p f m n u ∧
      u 224 = (CanonRows.nextFree p m n : ℤ) := by
  obtain ⟨v, first, args⟩ := ports_exact h ptr cols rows free top
  obtain ⟨u, last, moves⟩ := movement_exact h args
  exact ⟨u, first.seq (last.enlarge (by decide)),
    ⟨(last.frame _ (by decide)).trans args.base, (last.frame _ (by decide)).trans args.cols,
      (last.frame _ (by decide)).trans args.rows, (last.frame _ (by decide)).trans args.free⟩, moves⟩

#print axioms text
#print axioms sampled
#print axioms code
#print axioms sampledCode
#print axioms regroup
#print axioms restore_exact
end CVPRelease.HotSetup
