import ExactCVP.ReleaseWarmClearPlaced

/-!
# Entering before warm target formation

The initial height is saved by two real instructions. In both the
deterministic and fair-tape entries the caller supplies it only once.
The target loop's actual duration is retained through the call.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open WarmTargets (Bases)

def saveOps : Ops := [.const r[209] 0, .add r[209] r[207] r[209]]
def save : Text := block saveOps
def tagged : Text := .seq save (.seq WarmTargets.targets text)
def sampled : Text := .seq save (.seq WarmTargets.sampled text)

def taggedWrites (d : Bases) (f m n : ℕ) :=
  ({209} : Finset ℕ) ∪ (WarmTargets.writes d.left d.right m ∪ footprint f m n)

def taggedTicks (m n b : ℕ) := 2 + (WarmTargets.ticks m n b + ticks m n)

theorem tagged_clean : coinFree (lowered tagged) = true := rfl
theorem tagged_size : (lowered tagged).size = 406 := rfl
theorem sampled_size : (lowered sampled).size = 421 := rfl

variable {W V : Window} {s u : Memory} {d : Bases} {f m n b : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool} {P : Program} {x : State}

theorem save_exact (room : 257 < V.hi) (hm : m ≤ V.hi) (count : s 207 = (m : ℤ)) :
    ∃ u, ExactRun V save s u 2 {209} ∧ u 209 = (m : ℤ) := by
  have wm : addressBits m ≤ (V.env 0).width := address_word hm
  have safe : safeBlock V saveOps s := by
    simp [saveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, count, wm]
    omega
  have wr : writesIn {209} saveOps s := by
    simp [saveOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [saveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count]

theorem saved_inputs (place : WarmTargets.Layout W d m n) (fr : SameOutside {209} s u)
    (regs : WarmTargets.Regs s d n m) (mat : WarmTargets.MatrixAt s d.matrix B)
    (tgt : WarmTargets.ArrayAt s d.target t) (free : s 213 = (f : ℤ)) :
    WarmTargets.Regs u d n m ∧ WarmTargets.MatrixAt u d.matrix B ∧
    WarmTargets.ArrayAt u d.target t ∧ u 213 = (f : ℤ) := by
  have low := place.matrix.low
  have low' := place.target.low
  exact ⟨⟨⟨(fr 200 (by decide)).trans regs.base, (fr 201 (by decide)).trans regs.len⟩,
    (fr 202 (by decide)).trans regs.matrix, (fr 203 (by decide)).trans regs.target,
    (fr 204 (by decide)).trans regs.left, (fr 205 (by decide)).trans regs.right,
    (fr 207 (by decide)).trans regs.count⟩,
    mat.keep (fun i lo _ => fr i (by rw [Finset.mem_singleton]; omega)),
    tgt.keep (fun i lo _ => fr i (by rw [Finset.mem_singleton]; omega)),
    (fr 213 (by decide)).trans free⟩

theorem extended (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f) (b : ℕ) :
    WarmTargets.Layout (window f m n b) d m n := by
  have le : W.hi ≤ (window f m n b).hi := by
    change W.hi ≤ limit f m n
    rw [limit_eq]; omega
  exact ⟨⟨place.tape.low, place.tape.high.trans le⟩,
    ⟨place.matrix.low, place.matrix.high.trans le⟩, ⟨place.target.low, place.target.high.trans le⟩,
    ⟨place.left.low, place.left.high.trans le⟩, ⟨place.right.low, place.right.high.trans le⟩,
    place.split, place.sep⟩

theorem warm_keeps (place : WarmTargets.Layout W d m n)
    (fr : SameOutside (WarmTargets.writes d.left d.right m) s u)
    (i : ℕ) (hi : i = 209 ∨ i = 213) : u i = s i := by
  have := place.left.low
  have := place.right.low
  apply fr
  rw [WarmTargets.mem_writes, WarmTargets.mem_scratch, WarmTargets.mem_computing,
    WarmTargets.mem_folding]
  omega

theorem save_room (place : WarmTargets.Layout W d m n) : 257 < W.hi :=
  place.tape.low.trans_le ((Nat.le_add_right ..).trans place.tape.high)

/-- Start from the original rational array and arbitrary tags. The output
loop makes no demand on the initial value of register 209. -/
theorem tagged_exact (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (fields : WarmTargets.Widths b B t) (regs : WarmTargets.Regs s d n m)
    (src : WarmTargets.Inputs s d B t w) (free : s 213 = (f : ℤ)) :
    ∃ u j, j ≤ WarmTargets.ticks m n b ∧
      ExactRun (window f m n b) tagged s u (2+(j+ticks m n)) (taggedWrites d f m n) ∧
      Result d f b B t w u := by
  have ext := extended place alloc b
  obtain ⟨a, head, height⟩ := save_exact (save_room ext) ext.count regs.count
  obtain ⟨args, mat, tgt, next⟩ := saved_inputs place head.frame regs src.matrix src.target free
  have low := place.tape.low
  have tape : TapeRAM.Resident a d.tape w :=
    fun i => (head.frame _ (by rw [Finset.mem_singleton]; omega)).trans (src.tape i)
  have wide : WarmTargets.width n b ≤ (window f m n b).width := by
    change _ ≤ (m*n+m+1)*WarmTargets.width n b
    rw [Nat.succ_mul]; omega
  obtain ⟨v, j, steps, le, out, fr, pre⟩ := WarmTargets.targets_runs ext wide fields args
    ⟨mat, tgt, tape⟩
  have mid : ExactRun (window f m n b) WarmTargets.targets a v j
      (WarmTargets.writes d.left d.right m) := ⟨steps, fr, pre⟩
  obtain ⟨u, last, result⟩ := warm_clear_exact place alloc out fields.matrix
    ((warm_keeps place fr 209 (.inl rfl)).trans height)
    ((warm_keeps place fr 213 (.inr rfl)).trans next)
  have path := (mid.enlarge (Finset.subset_union_left (s₂ := footprint f m n))).seq
    (last.enlarge Finset.subset_union_right)
  exact ⟨u, j, le, (head.enlarge Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right), result⟩

theorem tagged_runs (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (fields : WarmTargets.Widths b B t) (regs : WarmTargets.Regs s d n m)
    (src : WarmTargets.Inputs s d B t w) (free : s 213 = (f : ℤ)) :
    Runs (window f m n b) tagged s (taggedTicks m n b) (taggedWrites d f m n)
      (Result d f b B t w) := by
  obtain ⟨u, j, le, path, result⟩ := tagged_exact place alloc fields regs src free
  exact ⟨u, _, path.steps, Nat.add_le_add_left (Nat.add_le_add_right le _) _,
    result, path.frame, path.writes⟩

theorem tagged_placed (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (fields : WarmTargets.Widths b B t) (regs : WarmTargets.Regs x.mem d n m)
    (src : WarmTargets.Inputs x.mem d B t w) (free : x.mem 213 = (f : ℤ))
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image tagged x.pc)) :
    ∃ y j, j ≤ WarmTargets.ticks m n b ∧
      CacheRAM.Charged (window f m n b) P x y tagged 406 (2+(j+ticks m n))
        (taggedWrites d f m n) (Result d f b B t w) ∧
      DenomRAM.Billed P x y (2+(j+ticks m n)) := by
  obtain ⟨_, j, le, path, result⟩ := tagged_exact place alloc fields regs src free
  obtain ⟨y, ret⟩ := CacheRAM.charge path result tagged_size live here
  exact ⟨y, j, le, ret, QueryRAM.billed path tagged_clean live here ret.deterministic ret.live⟩

#print axioms tagged
#print axioms sampled
#print axioms tagged_runs
#print axioms tagged_placed

end CVPRelease.WarmClear
