import ExactCVP.ReleaseSetupBudget

/-!
# Window construction and index word

The only temporaries in addition to the counter bank are the radius
and the tail parameter in 23 and 24. No code in this file visits a
candidate or computes an address from either endpoint.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open SamplingABI (T count indexSize lo)
open ScalarBounds (ratBits radius)

/-- Exact union of the possible write destinations of setup. -/
def writes : Finset ℕ := loopWrites ∪ {23, 24, 230, 231, 232, 233, 234, 235, 236}

theorem mem_writes {i : ℕ} :
    i ∈ writes ↔ (20 ≤ i ∧ i ≤ 24) ∨ (230 ≤ i ∧ i ≤ 236) ∨ i = 256 := by
  simp only [writes, loopWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

def saveIndexOps : Ops := [.const r[22] 0, .add r[233] r[21] r[22]]

def indexText : Text := .seq sizeText (block saveIndexOps)

def endsText : Text := .seq (block lowerOps) (.seq (block cellsOps) indexText)

def windowText : Text := .seq widthText (.seq (block radiusOps) endsText)

def indexWrites : Finset ℕ := loopWrites ∪ {233}

def endsWrites : Finset ℕ := loopWrites ∪ {231, 232, 233}

def windowWrites : Finset ℕ := endsWrites ∪ {23, 24}

structure Cells (m : Memory) (q c : ℚ) (p : ℕ) : Prop where
  lower : m 231 = lo q c p
  cells : m 232 = (count q c p : ℤ)
  indexBits : m 233 = (indexSize q c p : ℤ)

variable {W : Window} {m u : Memory} {q c : ℚ} {w p : ℕ}

theorem input_frame {E : Finset ℕ} (input : SamplingABI.Input m q c p)
    (fr : SameOutside E m u) (sub : E ⊆ writes) : SamplingABI.Input u q c p := by
  have keep := frame_mono fr sub
  exact ⟨(keep 220 (by decide)).trans input.qnum, (keep 221 (by decide)).trans input.qden,
    (keep 222 (by decide)).trans input.cnum, (keep 223 (by decide)).trans input.cden,
    (keep 224 (by decide)).trans input.precision⟩

private theorem save_index_run {n : ℕ} (room : 256 < W.hi) (wide : n ≤ (W.env 0).width)
    (val : m 21 = (n : ℤ)) :
    Runs W (block saveIndexOps) m 2 {22, 233} (fun v => v 233 = (n : ℤ)) := by
  have zero : bits (0 : ℤ) = 0 := rfl
  have := size_self n
  refine Runs.block saveIndexOps ?_ ?_ ?_
  · simp [saveIndexOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, val, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [saveIndexOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [saveIndexOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, val]

theorem index_run (room : 256 < W.hi) (wide : w + p + 5 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (val : m 20 = ((count q c p - 1 : ℕ) : ℤ)) :
    Runs W indexText m (7 * (w + p + 5) + 6) indexWrites
      (fun v => v 233 = (indexSize q c p : ℤ)) := by
  have len := index_le hq hw hp c
  rw [index_eq] at len
  have path := (size_run room (by omega) (len.trans wide) val).seq fun _ _ h =>
    save_index_run room (len.trans wide) h
  exact path.mono (by decide) (by omega) (fun _ _ h => by rw [index_eq]; exact h)

theorem ends_run (room : 256 < W.hi) (wide : w + p + 5 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (input : SamplingABI.Input m q c p) (rad : m 23 = (radius q p : ℤ)) :
    Runs W endsText m (7 * (w + p + 5) + 16) endsWrites (fun v => Cells v q c p) := by
  have first := lower_run room wide hq hw hc hp input rad
  have path := first.seq (fun _ fr lv =>
    (cells_run room wide hq hw hc hp (input_frame input fr (by decide))
      ((fr 23 (by decide)).trans rad) lv).seq fun _ fr' vs =>
        (index_run room wide hq hw hp vs.1).result fun v keep ix =>
          (show Cells v q c p from
            ⟨(keep 231 (by decide)).trans ((fr' 231 (by decide)).trans lv),
              (keep 232 (by decide)).trans vs.2, ix⟩))
  exact path.mono (by decide) (by omega) (fun _ _ h => h)

/-- Produce the three indexing fields and retain T for the budget block. -/
theorem window_run (room : 256 < W.hi) (wide : w + p + 5 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (input : SamplingABI.Input m q c p) :
    Runs W windowText m (20 * w + 7 * p + 71) windowWrites
      (fun v => Cells v q c p ∧ v 24 = (T p : ℤ)) := by
  have first := width_run room (by omega : w + 2 ≤ (W.env 0).width) hq hw input
  have path := first.seq (fun _ fr width =>
    (radius_run room wide hw width ((fr 224 (by decide)).trans input.precision)).seq
      fun _ fr' r =>
        (ends_run room wide hq hw hc hp
          (input_frame input (frame_union_trans fr fr') (by decide)) r.1).result
            fun _ keep cells => And.intro cells ((keep 24 (by decide)).trans r.2))
  exact path.mono (by decide) (by omega) (fun _ _ h => h)

end CVPRelease.Setup
