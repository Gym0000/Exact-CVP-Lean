import ExactCVP.ReleasePeelRAMLink

/-! # Address drift and a common envelope for every iteration -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)


/-- The sum of the actual input counts of the first k middle passes. -/
noncomputable def traffic (a : Source) : ℕ → ℕ
  | 0 => 0
  | k+1 => a.u + traffic (nextSource a) k

/-- Counts are measured before the pass, so every middle allocation
is included even when its output is empty. -/
theorem drift (a : Source) (k : ℕ) :
    (descend a k).p = a.p + k*a.n + traffic a k*(a.n+10) := by
  induction k generalizing a with
  | zero => simp [descend,traffic]
  | succ k ih =>
    rw [descend,ih,traffic,next_ptr,show (nextSource a).n = a.n from rfl]
    ring

theorem descend_dim (a : Source) (k : ℕ) : (descend a k).n = a.n := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (nextSource a)

theorem halve (a : Source) : 2*(nextSource a).u ≤ a.u :=
  Middle.twice_hits_le (Middle.byHome a.table.key) a.table.side

theorem traffic_le (a : Source) (k : ℕ) :
    traffic a k + 2*(descend a k).u ≤ 2*a.u := by
  induction k generalizing a with
  | zero => simp [traffic,descend]
  | succ k ih =>
    rw [traffic,descend]
    have := ih (nextSource a)
    have := halve a
    omega

theorem bottom_dim (a : Source) : (bottom a).n = a.n := descend_dim a _

theorem bottom_level (a : Source) : (bottom a).j = 0 := by
  suffices aux : ∀ i (b : Source), b.j = i → (descend b i).j = 0 from aux a.j a rfl
  intro i
  induction i with
  | zero => exact fun _ h => h
  | succ i ih =>
    intro b h
    exact ih (nextSource b) (by rw [next_level,h,Nat.add_sub_cancel])

theorem free_eq (a : Source) (B : ℕ) :
    firstFree a B = a.p + a.j*a.n + traffic a a.j*(a.n+10) +
      a.n + 8*(bottom a).u + B*(a.n+4) := by
  rw [firstFree,Source.root_cells,bottom_dim,show (bottom a).p = _ from drift a a.j]

theorem free_le (a : Source) (B : ℕ) :
    firstFree a B ≤ a.p + (a.j+1)*a.n + 2*a.u*(a.n+10) + B*(a.n+4) := by
  have h : traffic a a.j + 2*(bottom a).u ≤ 2*a.u := traffic_le a a.j
  have mul := Nat.mul_le_mul_right (a.n+10) h
  rw [Nat.add_mul,Nat.mul_add (2*(bottom a).u)] at mul
  rw [free_eq,Nat.succ_mul a.j a.n]
  omega

variable {a : Source} {k B : ℕ} {W : Window}

theorem ptr_le (a : Source) (B : ℕ) : a.p ≤ firstFree a B := by rw [free_eq]; omega

theorem free_step (level : a.j = k+1) (B : ℕ) : firstFree a B = firstFree (nextSource a) B := by
  rw [firstFree,firstFree,bottom_step level]

theorem dest_step (level : a.j = k+1) (B : ℕ) : dest a B = dest (nextSource a) B := by
  rw [dest,dest,bottom_step level]

theorem routes_step (level : a.j = k+1) (B : ℕ) : routes a B = routes (nextSource a) B := by
  rw [routes,routes,bottom_step level]

theorem middle_end (level : a.j = k+1) (B : ℕ) : a.midWindow.hi ≤ firstFree a B := by
  rw [free_step level]
  exact ptr_le (nextSource a) B

/-- Only bit lengths of the row count and grouping parameter appear here. -/
noncomputable def width (a : Source) :=
  RouteKeysRAM.payload a.n a.j a.table.coeffBits a.table.pathBits + a.u.size + (2*a.N).size

noncomputable def window (a : Source) (B : ℕ) : Window :=
  ⟨258,firstFree a B,width a,by decide⟩

structure Enough (W : Window) (a : Source) (B : ℕ) : Prop where
  last : firstFree a B ≤ W.hi
  wide : width a ≤ W.width

theorem enough (a : Source) (B : ℕ) : Enough (window a B) a B := ⟨le_rfl,le_rfl⟩

theorem Enough.room (ok : Enough W a B) (h : Valid a) : 256 < W.hi :=
  h.high.trans_le ((ptr_le a B).trans ok.last)

theorem Enough.level (ok : Enough W a B) : a.j.size ≤ (W.env 0).width := by
  have full := ok.wide
  have := Setup.size_self a.j
  unfold width RouteKeysRAM.payload at full
  simp only [Window.env]
  omega

theorem Enough.layer (ok : Enough W a B) : LayerJoin.width a.table a.N ≤ W.width :=
  (LayerJoin.width_bound a.table a.N a.table.fits_coeff a.table.path_bound).trans ok.wide

theorem Enough.next (ok : Enough W a B) (level : a.j = k+1)
    (x : (nextSource a).table.coeffBits ≤ a.table.coeffBits)
    (r : (nextSource a).table.pathBits ≤ a.table.pathBits) :
    Enough W (nextSource a) B := by
  refine ⟨(free_step level B).ge.trans ok.last,le_trans ?_ ok.wide⟩
  have count := halve a
  have size := Nat.size_le_size (show (nextSource a).u ≤ a.u by omega)
  have mul := Nat.mul_le_mul_right a.n (show (nextSource a).j+2 ≤ a.j+2 by rw [next_level]; omega)
  unfold width RouteKeysRAM.payload
  rw [show (nextSource a).n = a.n from rfl,show (nextSource a).N = a.N from rfl]
  have := next_level a
  omega

#print axioms drift
#print axioms traffic_le
#print axioms free_eq
#print axioms free_le
#print axioms Enough.next

end CVPRelease.PeelRAM
