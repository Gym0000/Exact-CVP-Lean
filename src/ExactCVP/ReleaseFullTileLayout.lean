import ExactCVP.ReleaseFullTileSelect

/-! # The dynamic descriptor bank and contiguous workspace -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


/-- Three read-only bases and the first word available for padding. -/
structure Locations where
  x : ℕ
  y : ℕ
  z : ℕ
  pad : ℕ

def triple (n : ℕ) := n + (n+n)
def src (h T d : ℕ) := h + triple (T*d)
def base (h T d : ℕ) := src h T d + triple (T*T)

theorem src_eq (h T d : ℕ) : src h T d = h + 3*T*d := by
  unfold src triple
  ring

theorem base_eq (h T d : ℕ) : base h T d = src h T d + 3*T*T := by
  unfold base triple
  ring

/-- Even at stride zero, lengths used in cursor arithmetic can be large. -/
def window (a b c h T d w : ℕ) : Window :=
  ⟨258, max a (max b (max c (base h T d))), 2*w, by decide⟩

/-- Original tables may overlap. The caller chooses their locations below
the dirty workspace. No separation or length in words is needed between
the three read-only regions. -/
structure Layout (l : Locations) (a b c d : ℕ) : Prop where
  hx : 256 < l.x
  hy : 256 < l.y
  hz : 256 < l.z
  ex : l.x+a*d ≤ l.pad
  ey : l.y+b*d ≤ l.pad
  ez : l.z+c*d ≤ l.pad
  high : 258 ≤ l.pad

variable {a b c T d h w : ℕ} {l : Locations} {m u : Memory}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}

/-- The twelve caller words. All remain valid throughout the invocation. -/
structure Descriptors (l : Locations) (d : ℕ) (g : Split.BlockId a b c T) (m : Memory) : Prop where
  lenX : m 100 = (a : ℤ)
  lenY : m 101 = (b : ℤ)
  lenZ : m 102 = (c : ℤ)
  stride : m 103 = (d : ℤ)
  side : m 104 = (T : ℤ)
  gx : m 105 = (g.1.val : ℤ)
  gy : m 106 = (g.2.1.val : ℤ)
  gz : m 107 = (g.2.2.val : ℤ)
  x : m 108 = (l.x : ℤ)
  y : m 109 = (l.y : ℤ)
  z : m 110 = (l.z : ℤ)
  scratch : m 111 = (l.pad : ℤ)

structure Original (l : Locations) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c T) (m : Memory) : Prop where
  regs : Descriptors l d g m
  xs : TableAt m l.x J.x
  ys : TableAt m l.y J.y
  zs : TableAt m l.z J.z

structure Bounds (w : ℕ) (J : Split.IntInput a b c d) : Prop where
  xs : FitsTable w J.x
  ys : FitsTable w J.y
  zs : FitsTable w J.z

/-- The first scratch word, signed array cells and low work registers
may have arbitrary incoming values. Only the tail starting at base is clean. -/
structure Input (l : Locations) (w : ℕ) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c T) (m : Memory) : Prop where
  pos : 0 < T
  layout : Layout l a b c d
  bounds : Bounds w J
  original : Original l J g m
  clean : Guest.Clean (base l.pad T d) m

/-- The computed ports are shared by all three table copies, all three
matrix calls, and the final handoff. -/
structure Pointers (h T d : ℕ) (m : Memory) : Prop where
  y : m 120 = ((h+T*d : ℕ) : ℤ)
  z : m 121 = ((h+T*d+T*d : ℕ) : ℤ)
  ab : m 122 = (src h T d : ℤ)
  bc : m 123 = ((src h T d+T*T : ℕ) : ℤ)
  ca : m 124 = ((src h T d+T*T+T*T : ℕ) : ℤ)
  side : m 203 = (T : ℤ)
  stride : m 205 = (d : ℤ)
  dock : ShiftBlock.Registers (src h T d) (base h T d) T m

theorem ceiling (a b c h T d w : ℕ) :
    base h T d ≤ (window a b c h T d w).hi := by
  simp only [window]
  omega

theorem side_le (h T d : ℕ) : T ≤ base h T d := by
  have := Nat.le_mul_self T
  unfold base triple
  omega

theorem stride_le (ht : 0 < T) (h d : ℕ) : d ≤ base h T d := by
  have := Nat.le_mul_of_pos_left d ht
  unfold base src triple
  omega

theorem env_width (a b c h T d w : ℕ) : w ≤ ((window a b c h T d w).env 0).width := by
  simp only [window, Window.env]
  omega

theorem Bounds.widen (hw : Bounds w J) (h T : ℕ) :
    Bounds ((window a b c h T d w).env 0).width J :=
  ⟨fun i j => (hw.xs i j).trans (env_width ..),fun i j => (hw.ys i j).trans (env_width ..),
   fun i j => (hw.zs i j).trans (env_width ..)⟩

theorem Original.keep (o : Original l J g m) (lay : Layout l a b c d)
    (low : ∀ i, 100 ≤ i → i ≤ 111 → u i = m i)
    (high : ∀ i, 256 < i → i < l.pad → u i = m i) : Original l J g u := by
  have tab {n p : ℕ} {X : IntTable n d} (hp : 256 < p) (e : p+n*d ≤ l.pad)
      (data : TableAt m p X) : TableAt u p X := by
    intro i j
    have := Edge.flat_bound i j
    exact (high _ (by omega) (by omega)).trans (data i j)
  refine ⟨?_,tab lay.hx lay.ex o.xs,tab lay.hy lay.ey o.ys,tab lay.hz lay.ez o.zs⟩
  have r := o.regs
  constructor <;> rw [low _ (by decide) (by decide)] <;> exact (by cases r; assumption)

theorem Pointers.keep {q n : ℕ} (p : Pointers h T d m)
    (hq : 256 < q) (fr : SameOutside (changes q n) m u) : Pointers h T d u := by
  have same (i : ℕ) (hi : 120 ≤ i ∧ i ≤ 124 ∨ i = 203 ∨ i = 205 ∨
      i = 210 ∨ i = 254 ∨ i = 212) : u i = m i := fr _ (by rw [mem_changes]; omega)
  rcases p with ⟨_,_,_,_,_,_,_,⟨_,_,_⟩⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩⟩ <;> rw [same _ (by decide)] <;> assumption

#print axioms src
#print axioms base
#print axioms window
#print axioms Original.keep

end CVPRelease.FullTile
