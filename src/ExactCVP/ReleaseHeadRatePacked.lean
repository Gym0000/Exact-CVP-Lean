import ExactCVP.ReleaseHeadRateFamily

/-! # Using the original packed inputs over arbitrary old memory -/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ForestLoop (Batch)
open FreshForest (pre)
open LinftySVP.Algorithm (Memory State Program init)
open ScalarBounds (bits)

variable {D c base : ℕ} {t : Batch} {q : Request t.d t.r D c} {a : Args} {P : Program}
  {mode : Bool}

def chartLength (mode : Bool) (n c : ℕ) := if mode then c*n+c else c*(2+2*n)

def packed (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c) (base : ℕ) :=
  TreeHead.packed a q base (chartLength mode t.n c)

theorem packed_cursor (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (base : ℕ) :
    (packed mode t a q base).p.size ≤ base.size + 2*q.xs.length.size + 4*t.n + 24 := by
  have n := Setup.size_self t.n
  have cut : c.size ≤ t.n := (Setup.size_self _).trans q.hk
  have two : (2:ℕ).size ≤ 2 := by decide
  have chart : (chartLength mode t.n c).size ≤ 2*t.n+4 := by
    cases mode
    · have row : (2+2*t.n).size ≤ t.n+3 :=
        ScalarBounds.size_add (by omega) ((ScalarBounds.size_mul two n).trans (by omega))
      exact (ScalarBounds.size_mul cut row).trans (by omega)
    · exact ScalarBounds.size_add ((ScalarBounds.size_mul cut n).trans (by omega)) (by omega)
  have records := ScalarBounds.size_mul (le_refl q.xs.length.size)
    ((Nat.size_le_size (Nat.sub_le t.n c)).trans n)
  have sums := LeafPorts.Params.sum_bits base q.xs.length
  have last := LeafPorts.Params.sum_bits (base+q.xs.length) (q.xs.length*(t.n-c))
  have rows := LeafPorts.Params.sum_bits (base+q.xs.length+q.xs.length*(t.n-c))
    (chartLength mode t.n c)
  have endAt := LeafPorts.Params.sum_bits
    (base+q.xs.length+q.xs.length*(t.n-c)+chartLength mode t.n c) (2*c)
  have pairs := ScalarBounds.size_mul two cut
  change (max 265 (base+q.xs.length+q.xs.length*(t.n-c)+chartLength mode t.n c+2*c)).size ≤ _
  exact PickRow.size_max ((by decide : Nat.size 265 ≤ 9).trans (by omega)) (by omega)

/-- This polynomial uses the initial base and the old counter lengths.
All four array addresses and the matrix cursor are eliminated. -/
def packedSize (t : Batch) (a : Args) (q : Request t.d t.r D c) (base pc : ℕ) :=
  readerSize q + siteSize {a with p := base} pc + 2*bits q.xs.length + 4*t.n + 24

theorem packed_size (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (base pc : ℕ) :
    inputSize (packed mode t a q base) q pc ≤ packedSize t a q base pc := by
  have h := packed_cursor mode t a q base
  simp only [inputSize,packedSize,siteSize,ScalarBounds.bits_eq_size,packed,TreeHead.packed] at h ⊢
  omega

/-- Direct mode is available at any one of the three degeneracies.
The cache case works at arbitrary cuts and rectangles. -/
theorem pack (valid : TreeHead.Valid a q) (high : 257 < base)
    (usable : mode = true ∨ c = 0 ∨ t.d = 0 ∨ t.r = 0) (old : Memory) :
    let x := packed mode t a q base
    ∃ m, TreeHead.Entry x q m ∧ Source mode t x q m ∧ TreeHead.Dirty x old m := by
  cases mode
  · obtain ⟨m,e,r,dirty⟩ := TreeHead.packed_input a q old high valid
      (usable.resolve_left (by decide))
    exact ⟨m,e,⟨r.room,r.data q.M,usable.resolve_left (by decide)⟩,dirty⟩
  · exact TreeHead.Cached.packed_input a q old high valid

theorem packed_run (valid : TreeHead.Valid a q) (high : 257 < base)
    (usable : mode = true ∨ c = 0 ∨ t.d = 0 ∨ t.r = 0) (old : Memory) (pc clock peak : ℕ)
    (site : Guest.Placed P pc (pre mode pc)) :
    let x := packed mode t a q base
    let U := scalar (packedSize t a q base pc)
    ∃ m, TreeHead.Entry x q m ∧ TreeHead.Dirty x old m ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      ∃ fuel price E μ, Placed mode t x q P s U fuel price E μ := by
  intro x U
  obtain ⟨m,e,src,dirty⟩ := pack valid high usable old
  refine ⟨m,e,dirty,?_⟩
  intro s
  obtain ⟨r,u⟩ := sizes (packed_size mode t a q base pc)
  exact placed (s := s) e src rfl site
    (uniform r u valid.full valid.positive (before_of_fit e.fit) le_rfl mode)

#print axioms chartLength
#print axioms packed
#print axioms packedSize
#print axioms packed_cursor
#print axioms packed_size
#print axioms pack
#print axioms packed_run

end CVPRelease.HeadRate
