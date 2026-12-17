import ExactCVP.ReleaseHotSetupReturn

/-!
# The deterministic execution after the draw

The two normalization loops use their own realized duration j. It is kept
in the execution witness, with no common stopping time assumed for different tapes.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

variable {p F m n b : ℕ} {s u v : Memory} {B : Basis m n} {t : Fin m → ℚ}
  {c : Bool} {w : Tape n}

def elapsed (c : Bool) (m n j : ℕ) :=
  j + (WarmClear.ticks m n + (extraTicks c m n + 13))

theorem suffix_exact (e : Source p F B t s) (a : Drawn p F B t w u)
    (fields : WarmTargets.Widths b B t) (rank : c = true → LinearIndependent ℚ B.col) :
    ∃ z j, j ≤ WarmTargets.ticks m n b ∧
      ExactRun (window F m n b) (suffix c) u z (elapsed c m n j) (writes c F m n) ∧
      Output c p F b B t w z := by
  have place := e.layout b
  have top := (order F m n).2
  have low := e.low
  obtain ⟨x, j, steps, bound, warm, frame, pre⟩ :=
    targets_runs place le_rfl fields a.regs a.input
  have keep (i : ℕ) (hi : i = 209 ∨ i = 213 ∨ 217 ≤ i ∧ i ≤ 219 ∨ 232 ≤ i ∧ i ≤ 234) :
      x i = u i := by
    apply frame
    rw [trim, Finset.mem_filter, WarmTargets.mem_writes, WarmTargets.mem_scratch,
      WarmTargets.mem_computing, WarmTargets.mem_folding]
    simp only [bases]
    omega
  obtain ⟨y, path, out⟩ := WarmClear.warm_clear_exact place le_rfl warm fields.matrix
    ((keep _ (by decide)).trans a.height) ((keep _ (by decide)).trans a.free)
  have ptr : Pointers p F m n y := by
    apply a.ptr.keep
    intro i hi
    apply Eq.trans _ (keep _ (.inr (.inr hi)))
    apply path.frame
    rw [WarmClear.footprint, WarmClear.mem_writes, WarmClear.mem_bank]
    simp only [warmWindow, WarmTargets.window, shift]
    omega
  obtain ⟨z, last, post⟩ := return_exact (e.room_in b) place out ptr fields rank
  have start : ExactRun (warmWindow F m n b) WarmTargets.targets u x j
      (trim (WarmTargets.writes (F+n) (F+n+2*m) m)) := ⟨steps, frame, pre⟩
  have dw : WarmTargets.width n b ≤ width m n b := by unfold width; omega
  have cw : WarmClear.width m n b ≤ width m n b := by unfold width; omega
  have first := WarmClear.Caches.widen (V := window F m n b) start (top.1.trans top.2) dw
  have mid := WarmClear.Caches.widen (V := window F m n b) path top.2 cw
  exact ⟨z, j, bound, (first.enlarge targets_sub).seq ((mid.enlarge clear_sub).seq last), post⟩

theorem suffix_runs (e : Source p F B t s) (a : Drawn p F B t w u)
    (fields : WarmTargets.Widths b B t) (rank : c = true → LinearIndependent ℚ B.col) :
    Runs (window F m n b) (suffix c) u (tailTicks c m n b) (writes c F m n)
      (Output c p F b B t w) := by
  obtain ⟨z, j, bound, path, out⟩ := suffix_exact e a fields rank
  exact ⟨z, _, path.steps, Nat.add_le_add_right bound _, out, path.frame, path.writes⟩

/-- The controller's protected words, old high memory, the entire original
wire and the new clean tail are all consequences of the same frame. -/
structure Preserved (c : Bool) (p F : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (s u : Memory) : Prop where
  frame : SameOutside (writes c F m n) s u
  old : ∀ i, 257 ≤ i → i < F → u i = s i
  marker : u 257 = s 257
  bank : ∀ i, 44 ≤ i → i < 200 → u i = s i
  trial : ∀ i, 150 ≤ i → i ≤ 157 → u i = s i
  score : ∀ i, 221 ≤ i → i ≤ 223 → u i = s i
  header : ∀ i, 242 ≤ i → i ≤ 255 → u i = s i
  wire : WordsAt u p (CVPRelease.Input.fields B t)
  clean : Guest.Clean (cursor c F m n) u

theorem preserve (e : Entry p F B t s) (fr : SameOutside (writes c F m n) s u) :
    Preserved c p F B t s u := by
  have hi := e.low
  have hp := e.high
  have old (i : ℕ) (h : 257 ≤ i ∧ i < F ∨ 44 ≤ i ∧ i < 200 ∨ 221 ≤ i ∧ i ≤ 223 ∨
      242 ≤ i ∧ i ≤ 255) : u i = s i :=
    fr _ (by rw [mem_writes, mem_scratch, shift]; omega)
  refine ⟨fr, fun i l r => old i (.inl ⟨l,r⟩), old 257 (by omega),
    fun i l r => old i (by omega), fun i l r => old i (by omega),
    fun i l r => old i (by omega), fun i l r => old i (by omega), ?_, ?_⟩
  · intro i
    have len := i.isLt.trans_eq (CVPRelease.Input.fields_length B t)
    unfold CVPRelease.Input.fieldCount at len
    apply Eq.trans _ (e.wire i)
    apply fr
    rw [mem_writes, mem_scratch, shift]
    rcases e.end_wire with full | ⟨rfl, rfl, _⟩
    · omega
    · simp only [Nat.mul_zero] at len ⊢
      omega
  · intro i ge
    have bound := (cursor_bounds c F m n).1
    rw [stop_eq] at bound
    exact (fr i (by rw [mem_writes, mem_scratch]; omega)).trans (e.clean i (by omega))

theorem reenter (e : Entry p F B t s) (fr : SameOutside (writes c F m n) s u)
    (out : Output c p F b B t w u) : Entry p (cursor c F m n) B t u :=
  ⟨out.ports, e.high, e.room.trans ((order F m n).1.trans
    ((order F m n).2.1.trans (cursor_bounds c F m n).1)),
    (preserve e fr).wire, (preserve e fr).clean⟩

#print axioms suffix_exact
#print axioms suffix_runs
#print axioms preserve
#print axioms reenter
end CVPRelease.HotSetup
