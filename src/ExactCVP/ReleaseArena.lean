import ExactCVP.ReleaseVisitPrice

/-!
# Monotone scratch allocation over the entire rectangular schedule

A completed visit leaves the guest tail clear and publishes its pointer
in 220. The new base can be used directly by the next visit. Only actual
increments are summed, before taking the address bit length.
-/
namespace CVPRelease.Arena
open CVPRelease.BlockVisit
open CVP.Parameters
open FullTile (Locations Sizes)
open WalkFinish (sum_size product_size)

variable {a b c d N w i j B : ℕ} {J : Split.IntInput a b c d}
    {l : Locations} {g : Split.BlockId a b c N}

/-- Upper bound per visit. Neither this bound nor the ceiling is a machine argument. -/
def stride (N d w : ℕ) :=
  Dock.bank (FullTile.base 0 N d) N (TilePrice.heightBound (Edge.accWidth w d) N.size)

def maximum (l : Locations) (a b c N d w : ℕ) :=
  l.pad + a*b*c*stride N d w

def width (B w : ℕ) := 40*(B+w+1) + 80

def atOffset (l : Locations) (p : ℕ) : Locations := {l with pad := p}

theorem shifted (p N d h : ℕ) :
    PhysicalTile.next p N d h = p + PhysicalTile.next 0 N d h := by
  have hp : FullTile.base p N d = p + FullTile.base 0 N d := by
    simp only [FullTile.base,FullTile.src,Nat.zero_add,Nat.add_assoc]
  exact (congrArg (fun y => Dock.bank y N h) hp).trans (Dock.relocate p _ N h).2.2

theorem step (rows : FullTile.Bounds w J) (g : Split.BlockId a b c N) (p : ℕ) :
    frontier (atOffset l p) J g ≤ p + stride N d w := by
  obtain ⟨x,y,z⟩ := rows.signed g
  have cap := TilePrice.height_encode_le x y z
  change PhysicalTile.next p N d _ ≤ _
  rw [shifted]
  exact Nat.add_le_add_left (Dock.addresses_mono le_rfl le_rfl cap).2.2 _

theorem extend (rows : FullTile.Bounds w J) (g : Split.BlockId a b c N) {p : ℕ}
    (le : p ≤ l.pad + i * stride N d w) :
    frontier (atOffset l p) J g ≤ l.pad + (i+1)*stride N d w := by
  rw [Nat.succ_mul,← Nat.add_assoc]
  exact (step rows g p).trans (Nat.add_le_add_right le _)

theorem count (J : Split.IntInput a b c d) (pos : 0 < N) :
    (Split.schedule a b c N).length ≤ a*b*c := by
  rw [Split.schedule_length]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Chunks.block_count_bounds J.ha pos).2
    (Chunks.block_count_bounds J.hb pos).2) (Chunks.block_count_bounds J.hc pos).2

theorem stride_size (hn : N.size ≤ B) (hd : d.size ≤ B) :
    (stride N d w).size ≤ 12*B + 6*w + 37 := by
  have z : Sizes 0 0 0 0 N d B := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,hn,hd⟩
  have m := z.base_size
  have h := Dock.bank_size (FullTile.base 0 N d) N
    (TilePrice.heightBound (Edge.accWidth w d) N.size)
  have t := Setup.size_self (TilePrice.heightBound (Edge.accWidth w d) N.size)
  unfold stride TilePrice.heightBound Edge.accWidth at *
  omega

theorem maximum_size (sizes : Sizes a b c l.pad N d B) (w : ℕ) :
    (maximum l a b c N d w).size ≤ width B w := by
  have bound := stride_size (w := w) sizes.side sizes.stride
  have mul := product_size (a*b*c) (stride N d w)
  have m := product_size (a*b) c
  have e := product_size a b
  have final := sum_size l.pad (a*b*c*stride N d w)
  obtain ⟨_,_,_,_,_,_⟩ := sizes
  unfold maximum width
  omega

theorem uniform (sizes : Sizes a b c l.pad N d B) (J : Split.IntInput a b c d)
    (pos : 0 < N) {p : ℕ} (hi : p ≤ l.pad+i*stride N d w)
    (index : i ≤ (Split.schedule a b c N).length) : Sizes a b c p N d (width B w) := by
  have le : B ≤ width B w := by unfold width; omega
  have upto : p ≤ maximum l a b c N d w :=
    hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (index.trans (count J pos))) _)
  exact ⟨sizes.x.trans le,sizes.y.trans le,sizes.z.trans le,
    (Nat.size_le_size upto).trans (maximum_size sizes w),sizes.side.trans le,sizes.stride.trans le⟩

theorem width_rate {F W : Cost} (hf : HasRate F 0) (hw : HasRate W 0) :
    HasRate (fun i L => width (F i L) (W i L)) 0 :=
  (LinkRate.scale_rate 40 ((hf.add hw).add (LinkRate.const_rate 1))).add (LinkRate.const_rate 80)

end CVPRelease.Arena
