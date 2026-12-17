import ExactCVP.ReleaseSamplingABI
import ExactCVP.ReleaseDraw

/-!
# A two-word read from the resident tag tape

The only parameter registers read on entry are 225, 233 and 234. The two
calls share the cursor in 21. The exhausted countdown in 22 supplies zero
for the copies after each call. The index is parked in its final position
before the accumulator is reused.
-/

namespace CVPRelease.Roll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def prepare : Ops :=
  [.const r[20] 0, .add r[200] r[225] r[20], .add r[201] r[233] r[20]]

def advance : Ops :=
  [.add r[240] r[20] r[22], .add r[200] r[21] r[22], .add r[201] r[234] r[22]]

def finish : Ops :=
  [.add r[241] r[20] r[22], .add r[225] r[21] r[22]]

/-- Both calls execute even when the index falls outside the window. -/
def rollText : Text :=
  .seq (.seq (.seq (.seq (block prepare) Draw.packText) (block advance)) Draw.packText)
    (block finish)

theorem rollText_size : (lowered rollText).size = 38 := rfl
theorem rollText_clean : coinFree (lowered rollText) = true := rfl

/-- Instruction count including the two exit transfers and all eight copies
or initializations. -/
def ticks (n : ℕ) : ℕ := 9 * n + 22

theorem ticks_eq (s t : ℕ) :
    ticks (s + t) =
      prepare.length + Draw.ticks s + advance.length + Draw.ticks t + finish.length := by
  change 9 * (s + t) + 22 = 3 + (9 * s + 7) + 3 + (9 * t + 7) + 2
  omega

theorem ticks_le (n : ℕ) : ticks n ≤ 22 * (n + 1) := by unfold ticks; omega

def writes : Finset ℕ := Draw.writes ∪ {200, 201, 225, 240, 241}

theorem draw_subset : Draw.writes ⊆ writes := Finset.subset_union_left

theorem writes_spec {a : ℕ} :
    a ∈ writes ↔ (20 ≤ a ∧ a ≤ 24) ∨ a = 200 ∨ a = 201 ∨ a = 225 ∨
      a = 240 ∨ a = 241 ∨ a = 256 := by
  simp only [writes, Draw.writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem prepare_writes (m : Memory) : writesIn writes prepare m := by
  simp [writesIn, prepare, Named.Op.lower, Op.writeAddress, writes_spec]

theorem advance_writes (m : Memory) : writesIn writes advance m := by
  simp [writesIn, advance, Named.Op.lower, Op.writeAddress, writes_spec]

theorem finish_writes (m : Memory) : writesIn writes finish m := by
  simp [writesIn, finish, Named.Op.lower, Op.writeAddress, writes_spec]

/-- A tape can end exactly at the caller's upper limit. Only the larger of
the two individual words must fit the operand envelope. -/
structure Bounds (w : Window) (src s t : ℕ) : Prop where
  high : 257 < src
  end_le : src + (s + t) ≤ w.hi
  wide : max s t ≤ (w.env 0).width

variable {w : Window} {src s t : ℕ} {m u : Memory} {q c : ℚ} {p : ℕ}

theorem Bounds.of_width (high : 257 < src) (end_le : src + (s + t) ≤ w.hi)
    (wide : max s t ≤ w.width) : Bounds w src s t :=
  ⟨high, end_le, wide.trans (by simp [Window.env]; omega)⟩

theorem Bounds.first (h : Bounds w src s t) : Draw.Bounds w src s := by
  have := h.high
  have := h.end_le
  exact ⟨by omega, by omega, Draw.separated_of_high (by omega) _, (le_max_left ..).trans h.wide⟩

theorem Bounds.second (h : Bounds w src s t) : Draw.Bounds w (src + s) t := by
  have := h.high
  have := h.end_le
  exact ⟨by omega, by omega, Draw.separated_of_high (by omega) _, (le_max_right ..).trans h.wide⟩

/-- In particular no call disturbs the fields reserved for an answer. -/
def Preserved (m u : Memory) : Prop :=
  ∀ a, (220 ≤ a ∧ a ≤ 224) ∨ (226 ≤ a ∧ a ≤ 239) ∨ (242 ≤ a ∧ a ≤ 255) → u a = m a

theorem preserved_of_frame (fr : SameOutside writes m u) : Preserved m u := by
  intro a ha
  exact fr a (by rw [writes_spec]; omega)

theorem header_of_frame (fr : SameOutside writes m u) (hdr : SamplingABI.Header m q c p) :
    SamplingABI.Header u q c p := by
  have keep := preserved_of_frame fr
  exact ⟨⟨(keep 220 (by decide)).trans hdr.qnum, (keep 221 (by decide)).trans hdr.qden,
    (keep 222 (by decide)).trans hdr.cnum, (keep 223 (by decide)).trans hdr.cden,
    (keep 224 (by decide)).trans hdr.precision⟩,
    (keep 230 (by decide)).trans hdr.mode, (keep 231 (by decide)).trans hdr.lower,
    (keep 232 (by decide)).trans hdr.cells, (keep 233 (by decide)).trans hdr.indexBits,
    (keep 234 (by decide)).trans hdr.coinBits, (keep 235 (by decide)).trans hdr.attempts,
    (keep 236 (by decide)).trans hdr.total⟩

/-- Applies to the entire resident tape, including any unconsumed suffix. -/
theorem tags_of_frame {xs : List Bool} (fr : SameOutside writes m u)
    (high : 257 < src) (data : Pilot.B.Tagged m src xs) : Pilot.B.Tagged u src xs :=
  fun i => (fr (src + i.val) (by rw [writes_spec]; omega)).trans (data i)

end CVPRelease.Roll
