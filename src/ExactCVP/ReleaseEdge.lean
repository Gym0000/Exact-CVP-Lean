import ExactCVP.ReleaseSplitInteger
import ExactCVP.Base
import ExactCVP.ReleaseEdgeBounds

/-!
# Physical signed cyclic edges

* `edgeText` takes row bases in 27 and 28 and dimension in 202. It returns
  `Split.intEdge` in 22. The only possible writes are 20–24 and 256.
* `tileText` takes the two input bases, dimension, side and output base
  in 200–204. These five words survive. It uses 20–29, 256 and exactly
  the output interval. All other memory is framed, even during the call.
* `edge_run` and `tile_run` are composable `Runs` contracts. `edge_placed`
  and `tile_placed` give exact instruction counts and charged spans.
  `tile_from_memory_placed` uses only physical input regions and registers.
* `edge_accesses` and `tile_accesses` expose the effective addresses and
  transferred values at every tick. `tile_indirect_safe` gives local bounds.
* `cyclic_tiles` specializes this same matrix text to each orientation of
  a block of a split integer instance. It starts with resident block rows.

The machine reads signed coordinates of at most w magnitude bits. All
products and all partial sums fit `accWidth w d = 2*w + 2 + d.size`.
The instruction budgets are `12*d + 6` and `T^2 * (12*d + 19) + 5`.
The log-cost bound multiplies the budget by the caller's `W.unit L`.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)

/-- Relocatable return fragment. Only the code address varies. -/
def edgeProgram (pc : ℕ) : Program := fragment ctl (lowered edgeText) pc

/-- The flat caller contains a single copy of the scalar loop. -/
def tileProgram (pc : ℕ) : Program := fragment ctl (lowered tileText) pc

theorem edgeProgram_length (pc : ℕ) : (edgeProgram pc).length = 17 := by
  rw [edgeProgram, fragment_length, edge_size]

theorem tileProgram_length (pc : ℕ) : (tileProgram pc).length = 34 := by
  rw [tileProgram, fragment_length, tile_size]

theorem edgeWrites_card : edgeWrites.card = 6 := by decide

/-- Ten direct working words and the compiler control cell suffice in
addition to the exact output range. -/
theorem tileWrites_card {out T : ℕ} (high : 256 < out) :
    (tileWrites out T).card = T^2 + 11 := by
  have sep : Disjoint controlWrites (rg out (T*T)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [mem_controlWrites] at ha
    rw [mem_rg] at hb
    omega
  rw [tileWrites, Finset.card_union_of_disjoint sep, show controlWrites.card = 11 by decide]
  simp [rg, pow_two, Nat.add_comm]

variable {W : Window} {w a b c T d : ℕ} {X Y : IntTable T d}

/-- Caller-facing contract for an oriented matrix. Only the selected
input and output ranges and the five descriptor registers are specified. -/
def WritesScores (W : Window) (w : ℕ) (X Y : IntTable T d) (A : IntTable T T) : Prop :=
  ∀ {p q out : ℕ} {m : Memory}, TileLayout W p q out T d → TileInput p q out X Y m →
    Runs W tileText m (tileTicks T d) (tileWrites out T)
      (fun u => Written p q out w X Y u ∧ TableAt u out A)

theorem writes_scores (hx : FitsTable w X) (hy : FitsTable w Y) (width : 2*w ≤ W.width) :
    WritesScores W w X Y (scores X Y) := by
  intro p q out m lay input
  obtain ⟨_, path, result⟩ := tile_exact_when_active lay input hx hy
    (fun ht => accWidth_fits (lay.dim_bound ht) width)
  exact path.runs ⟨result, result.matrix⟩

/-- The clamped rows need no extra bit allowance. Each of AB, BC and CA
uses the same text and the same ordered-row convention. In particular CA
squares the Z coordinate and has X as the second argument. -/
theorem cyclic_tiles (J : Split.IntInput a b c d) (g : Split.BlockId a b c T)
    (hx : FitsTable w J.x) (hy : FitsTable w J.y) (hz : FitsTable w J.z)
    (width : 2*w ≤ W.width) :
    let A := J.x ∘ Split.index J.ha g.1
    let B := J.y ∘ Split.index J.hb g.2.1
    let C := J.z ∘ Split.index J.hc g.2.2
    WritesScores W w A B (J.weights g).ab ∧
    WritesScores W w B C (J.weights g).bc ∧
    WritesScores W w C A (J.weights g).ca := by
  intro A B C
  have wa : FitsTable w A := fun i => hx (Split.index J.ha g.1 i)
  have wb : FitsTable w B := fun i => hy (Split.index J.hb g.2.1 i)
  have wc : FitsTable w C := fun i => hz (Split.index J.hc g.2.2 i)
  exact ⟨writes_scores wa wb width, writes_scores wb wc width, writes_scores wc wa width⟩

#print axioms edgeText
#print axioms tileText
#print axioms edgeProgram
#print axioms tileProgram
#print axioms edgeTicks
#print axioms tileTicks
#print axioms edge_placed
#print axioms tile_placed
#print axioms tile_from_memory_placed
#print axioms tile_indirect_safe
#print axioms cyclic_tiles

end CVPRelease.Edge
