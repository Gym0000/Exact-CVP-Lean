import ExactCVP.ReleaseTranscript
import ExactCVP.ReleaseAVWVectors
import ExactCVP.ReleaseChunks

/-!
# Rectangular tables and their clamped signed blocks

The schedule lists block identifiers only. Each signed input consists of three
pair tables. A local coordinate always names a genuine original triple.
-/

namespace CVPRelease.Split

open CVP.BlockSearch
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors

variable {a b c d T : ℕ}

/-- Three independent block indices. -/
abbrev BlockId (a b c T : ℕ) :=
  Fin (blocks a T) × Fin (blocks b T) × Fin (blocks c T)

/-- Lexicographic order, with the third block varying fastest. -/
def schedule (a b c T : ℕ) : List (BlockId a b c T) :=
  List.finRange (blocks a T) ×ˢ (List.finRange (blocks b T) ×ˢ List.finRange (blocks c T))

theorem mem_schedule (g : BlockId a b c T) : g ∈ schedule a b c T := by
  exact List.mem_product.mpr ⟨List.mem_finRange _,
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩⟩

theorem schedule_nodup (a b c T : ℕ) : (schedule a b c T).Nodup :=
  (List.nodup_finRange _).product ((List.nodup_finRange _).product (List.nodup_finRange _))

theorem schedule_length (a b c T : ℕ) :
    (schedule a b c T).length = blocks a T * blocks b T * blocks c T := by
  simp only [schedule, List.length_product, List.length_finRange, Nat.mul_assoc]

theorem schedule_ceilings (a b c T : ℕ) :
    (schedule a b c T).length = (a ⌈/⌉ T) * (b ⌈/⌉ T) * (c ⌈/⌉ T) :=
  schedule_length a b c T

/-- Rounding each side separately works even if all three lengths are below T. -/
theorem schedule_bound (a b c T : ℕ) :
    (schedule a b c T).length * T^3 ≤ (a + T) * (b + T) * (c + T) := by
  rw [schedule_length]
  calc
    _ = (blocks a T * T) * (blocks b T * T) * (blocks c T * T) := by ring
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (blocks_mul_le a T) (blocks_mul_le b T)) (blocks_mul_le c T)

/-- A nonempty rectangular problem. The coordinate dimension may be zero. -/
structure Input (a b c d : ℕ) where
  x : Table a d
  y : Table b d
  z : Table c d
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

/-- Signed weights in cyclic order AB, BC, CA. -/
structure Weights (T : ℕ) where
  ab : Edge T
  bc : Edge T
  ca : Edge T

/-- A common denominator computed without selecting any vector triple. -/
def tableDen (X : Table a d) : ℕ :=
  (List.ofFn fun i => (List.ofFn fun r => (X i r).den).prod).prod

theorem tableDen_eq (X : Table a d) : tableDen X = ∏ i, ∏ r, (X i r).den := by
  simp only [tableDen, List.prod_ofFn]

theorem tableDen_pos (X : Table a d) : 0 < tableDen X := by
  rw [tableDen_eq]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun r _ => (X i r).den_pos

theorem tableDen_fits (X : Table a d) : FitsDen (tableDen X) X := by
  rw [tableDen_eq]
  intro i r
  exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (X i j).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun k => ∏ j, (X k j).den) (Finset.mem_univ i))

/-- Keep the bound proof in the executable index free of axioms. -/
private theorem min_right (m n : ℕ) : min m n ≤ n := by
  rw [Nat.min_def]
  by_cases h : m ≤ n
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]

/-- Definitionally the index of the streaming copy, including its clamped suffix. -/
def index (ha : 0 < a) (i : Fin (blocks a T)) (j : Fin T) : Fin a :=
  ⟨min (i.val * T + j.val) (a - 1),
    Nat.lt_of_le_of_lt (min_right _ _) (Nat.sub_lt ha (Nat.succ_pos 0))⟩

theorem index_eq (ha : 0 < a) (i : Fin (blocks a T)) (j : Fin T) :
    index ha i j = address ha i j := rfl

open CVPBase.Distance in
/-- A single signed edge, computed by a list sum of cleared integer products. -/
def edge (D : ℕ) (x y : Fin d → ℚ) : ℤ :=
  let term := fun r => clear D (x r) * clear D (x r) + 2 * clear D (x r) * clear D (y r)
  (List.ofFn term).foldr (· + ·) 0

theorem edge_eq (D : ℕ) (X Y : Table T d) (i j : Fin T) :
    edge D (X i) (Y j) = pair D X Y i j := by
  unfold edge
  rw [← List.sum_eq_foldr, List.sum_ofFn]
  simp only [pair, pow_two]

namespace Input

variable (I : Input a b c d)

/-- Clearing by any positive common multiple gives the same ordering. -/
structure Fits (D : ℕ) : Prop where
  pos : 0 < D
  x : FitsDen D I.x
  y : FitsDen D I.y
  z : FitsDen D I.z

def denominator : ℕ := tableDen I.x * tableDen I.y * tableDen I.z

theorem denominator_fits : I.Fits I.denominator := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (tableDen_pos _) (tableDen_pos _)) (tableDen_pos _),
    fun i r => ?_, fun i r => ?_, fun i r => ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (tableDen_fits I.x i r) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (tableDen_fits I.y i r) _) _
  · exact dvd_mul_of_dvd_right (tableDen_fits I.z i r) _

def fallback : TripleIndex a b c := (⟨0, I.ha⟩, ⟨0, I.hb⟩, ⟨0, I.hc⟩)

/-- The specification uses the original rational squared norm. -/
def cost : TripleIndex a b c → ℚ := score I.x I.y I.z

/-- Recompute the comparison key from the original rows, with no access to
a reported weight or to the answers of the triangle solver. -/
def key (D : ℕ) (p : TripleIndex a b c) : ℤ :=
  let x := I.x p.1
  let y := I.y p.2.1
  let z := I.z p.2.2
  edge D x y + edge D y z + edge D z x

theorem key_eq {D : ℕ} (fit : I.Fits D) (p : TripleIndex a b c) :
    (I.key D p : ℚ) = (D : ℚ)^2 * I.cost p := by
  let X : Table 1 d := fun _ => I.x p.1
  let Y : Table 1 d := fun _ => I.y p.2.1
  let Z : Table 1 d := fun _ => I.z p.2.2
  change ((edge D (X 0) (Y 0) + edge D (Y 0) (Z 0) + edge D (Z 0) (X 0) : ℤ) : ℚ) = _
  rw [edge_eq D X Y, edge_eq D Y Z, edge_eq D Z X]
  exact pair_eq (D := D) (X := X) (Y := Y) (Z := Z)
    (fun _ => fit.x _) (fun _ => fit.y _) (fun _ => fit.z _) (0,0,0)

theorem key_le_iff {D : ℕ} (fit : I.Fits D) (p q : TripleIndex a b c) :
    I.key D p ≤ I.key D q ↔ I.cost p ≤ I.cost q := by
  have pos := fit.pos
  rw [← Int.cast_le (R := ℚ), I.key_eq fit, I.key_eq fit,
    mul_le_mul_iff_right₀ (by positivity : 0 < (D : ℚ)^2)]

def Optimal (p : TripleIndex a b c) : Prop := ∀ q, I.cost p ≤ I.cost q

/-- Lift using precisely the addresses of the physical chunk copies. -/
def lift (g : BlockId a b c T) (p : Coord T) : TripleIndex a b c :=
  (index I.ha g.1 p.1, index I.hb g.2.1 p.2.1, index I.hc g.2.2 p.2.2)

theorem lift_eq (g : BlockId a b c T) (p : Coord T) :
    I.lift g p = (address I.ha g.1 p.1, address I.hb g.2.1 p.2.1,
      address I.hc g.2.2 p.2.2) := rfl

theorem covers (hT : 0 < T) (q : TripleIndex a b c) :
    I.lift (blockOf hT q.1, blockOf hT q.2.1, blockOf hT q.2.2)
      (offsetOf hT q.1, offsetOf hT q.2.1, offsetOf hT q.2.2) = q := by
  simp only [lift_eq, address_inverse]

/-- Each side is a chunk of vectors, including repetitions of its final row. -/
def weights (D : ℕ) (g : BlockId a b c T) : Weights T :=
  let X := I.x ∘ index I.ha g.1
  let Y := I.y ∘ index I.hb g.2.1
  let Z := I.z ∘ index I.hc g.2.2
  ⟨fun i j => edge D (X i) (Y j), fun j k => edge D (Y j) (Z k),
   fun k i => edge D (Z k) (X i)⟩

theorem weights_eq (D : ℕ) (g : BlockId a b c T) :
    let X := Chunks.chunk I.ha I.x g.1
    let Y := Chunks.chunk I.hb I.y g.2.1
    let Z := Chunks.chunk I.hc I.z g.2.2
    I.weights D g = ⟨pair D X Y, pair D Y Z, pair D Z X⟩ := by
  intro X Y Z
  have eq (U V : Table T d) : (fun i j => edge D (U i) (V j)) = pair D U V :=
    funext fun i => funext fun j => edge_eq D U V i j
  rw [← eq X Y, ← eq Y Z, ← eq Z X]
  rfl

theorem original_eq {D : ℕ} (fit : I.Fits D) (g : BlockId a b c T) (p : Coord T) :
    let w := I.weights D g
    (original w.ab w.bc w.ca p : ℚ) = (D : ℚ)^2 * I.cost (I.lift g p) := by
  rw [I.weights_eq D g]
  exact pair_eq (D := D) (X := Chunks.chunk I.ha I.x g.1)
    (Y := Chunks.chunk I.hb I.y g.2.1) (Z := Chunks.chunk I.hc I.z g.2.2)
    (fun _ => fit.x _) (fun _ => fit.y _) (fun _ => fit.z _) p

/-- Every signed minimizer minimizes the true score in this block, including ties. -/
theorem local_best {D : ℕ} (fit : I.Fits D) (g : BlockId a b c T) (p : Coord T)
    (best : let w := I.weights D g
            ∀ q, original w.ab w.bc w.ca p ≤ original w.ab w.bc w.ca q) :
    ∀ q, I.cost (I.lift g p) ≤ I.cost (I.lift g q) := by
  intro q
  let w := I.weights D g
  have le : (original w.ab w.bc w.ca p : ℚ) ≤ original w.ab w.bc w.ca q := by
    exact_mod_cast best q
  rw [I.original_eq fit g p, I.original_eq fit g q] at le
  have pos := fit.pos
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (D : ℚ)^2)).mp le

/-- A witness for the analysis only. Neither the schedule nor the trials
consult a minimum. The block is fixed before any solver calls. -/
theorem optimal_block {D : ℕ} (fit : I.Fits D) (hT : 0 < T) :
    ∃ g ∈ schedule a b c T, ∀ p : Coord T,
      (let w := I.weights D g
       Walk.First w.ab w.bc w.ca p) → I.Optimal (I.lift g p) := by
  obtain ⟨q, _, hq⟩ := Finset.exists_min_image Finset.univ I.cost
    ⟨I.fallback, Finset.mem_univ _⟩
  let g := (blockOf hT q.1, blockOf hT q.2.1, blockOf hT q.2.2)
  refine ⟨g, mem_schedule g, ?_⟩
  intro p hp r
  have le := I.local_best fit g p (fun t => (hp t).1)
    (offsetOf hT q.1, offsetOf hT q.2.1, offsetOf hT q.2.2)
  rw [I.covers hT q] at le
  exact le.trans (hq r (Finset.mem_univ _))

end Input

#print axioms schedule
#print axioms schedule_ceilings
#print axioms schedule_bound
#print axioms tableDen
#print axioms Input.denominator
#print axioms Input.fallback
#print axioms Input.lift
#print axioms index
#print axioms edge
#print axioms Input.key
#print axioms Input.key_le_iff
#print axioms Input.weights
#print axioms index_eq
#print axioms Input.covers
#print axioms Input.weights_eq
#print axioms Input.denominator_fits
#print axioms Input.original_eq
#print axioms Input.optimal_block

end CVPRelease.Split
