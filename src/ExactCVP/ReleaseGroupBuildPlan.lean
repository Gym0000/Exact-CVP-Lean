import ExactCVP.ReleaseGroupSlice
import ExactCVP.ReleaseGroupOrder
import ExactCVP.ReleaseLabelMaterial
import ExactCVP.ReleaseOtherRows

/-! # Raw ports and consecutive allocation for dense grouping -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

/-- The seven original arrays may overlap. The only address of unused
memory supplied by the caller is the first available word `d`. -/
structure Sources where
  matrix : ℕ
  first : ℕ
  second : ℕ
  rows : ℕ
  other : ℕ
  shift : ℕ
  ids : ℕ
  d : ℕ

/-- Physical addresses computed by the two straight-line adapters. -/
structure Plan where
  left : LabelMaterial.Bases
  right : OtherRows.Bases
  sorted : ℕ
  tab : ℕ
  stop : ℕ
  desc : ℕ
  next : ℕ

/-- Reserve two coefficient tables, one key stream, two image tables,
a reusable vector, the other images, three sort arrays and descriptor
capacity for all occurrences. All lengths count individual RAM words. -/
def plan (x : Sources) (r v m n : ℕ) : Plan :=
  let minus := x.d + r*n
  let label := minus + r*n
  let mid := label + r
  let delta := mid + r*m
  let work := delta + r*m
  let out := work + n
  let sorted := out + v*m
  let tab := sorted + r
  let stop := tab + r
  let desc := stop + r
  ⟨⟨x.rows, x.shift, x.ids, x.d, minus, label, x.matrix, x.first, mid, delta⟩,
    ⟨x.matrix, x.shift, x.other, x.second, work, out⟩,
    sorted, tab, stop, desc, desc + (r+r)⟩

def space (r v m n : ℕ) := r*(2*n+2*m+6) + n + v*m

theorem plan_end (x : Sources) (r v m n : ℕ) :
    (plan x r v m n).next = x.d + space r v m n := by
  simp only [plan, space]
  ring

/-- A readable interval wholly below the allocator. Ends are exclusive. -/
structure Below (d a k : ℕ) : Prop where
  high : 256 < a
  bound : a+k ≤ d

structure Space (x : Sources) (u r v m n : ℕ) : Prop where
  start : 258 ≤ x.d
  matrix : Below x.d x.matrix (m*n)
  first : Below x.d x.first m
  second : Below x.d x.second m
  rows : Below x.d x.rows (u*n)
  other : Below x.d x.other (v*n)
  shift : Below x.d x.shift n
  ids : Below x.d x.ids (r*2)

/-- Scalar inputs only. Register 247 records the first list length,
which is used for validity of source IDs and need not be scanned. -/
structure Ports (x : Sources) (u r v m n : ℕ) (s : Memory) : Prop where
  num : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (x.matrix : ℤ)
  other : s 217 = (x.other : ℤ)
  second : s 218 = (x.second : ℤ)
  countY : s 220 = (v : ℤ)
  count : s 221 = (r : ℤ)
  rows : s 222 = (x.rows : ℤ)
  shift : s 223 = (x.shift : ℤ)
  ids : s 224 = (x.ids : ℤ)
  first : s 228 = (x.first : ℤ)
  countA : s 247 = (u : ℤ)
  free : s 248 = (x.d : ℤ)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

/-- The entire entry memory contract. The two words of an occurrence
are indices in the first list, in the given order. No uniqueness is needed. -/
structure Entry (x : Sources) (C : Twice.Cleared m n) (A : IntTable u n)
    (Y : IntTable v n) (h : Fin n → ℤ) (p : Pairs r u) (s : Memory) : Prop where
  ports : Ports x u r v m n s
  matrix : TableAt s x.matrix C.matrix
  first : RowAt s x.first C.first
  second : RowAt s x.second C.second
  rows : TableAt s x.rows A
  other : TableAt s x.other Y
  shift : RowAt s x.shift h
  ids : LabelMaterial.IdsAt s x.ids p

/-- A common magnitude width on the signed input arrays. -/
structure Bounds (w : ℕ) (C : Twice.Cleared m n) (A : IntTable u n)
    (Y : IntTable v n) (h : Fin n → ℤ) : Prop extends LabelMaterial.Bounds w C A h where
  other : FitsTable w Y
  second : Fits w C.second

theorem Bounds.right (a : Bounds w C A Y h) : OtherRows.Bounds w C Y h :=
  ⟨a.matrix, a.shift, a.other, a.second⟩

/-- The v counter can exceed every physical address when both dimensions vanish. -/
def top (x : Sources) (r v m n : ℕ) := max (plan x r v m n).next v

def width (u r n w : ℕ) :=
  GroupSlice.magnitudeBits u + 2*GroupSlice.magnitudeBits r + n + 3*(w+2) + 1

theorem width_eq (u r n w : ℕ) : width u r n w = u.size + 2*r.size + n + 3*(w+2) + 1 := by
  rw [width, GroupSlice.magnitudeBits_eq, GroupSlice.magnitudeBits_eq]

def window (x : Sources) (u r v m n w : ℕ) : Window :=
  ⟨258, top x r v m n, width u r n w, by decide⟩

/-- Sufficient conditions on an enclosing window. -/
structure Room (W : Window) (x : Sources) (u r v m n w : ℕ) : Prop where
  high : top x r v m n ≤ W.hi
  wide : width u r n w ≤ W.width

variable {W : Window}

theorem local_room (x : Sources) (u r v m n w : ℕ) :
    Room (window x u r v m n w) x u r v m n w := ⟨le_rfl, le_rfl⟩

theorem Room.endpt (q : Room W x u r v m n w) : (plan x r v m n).next ≤ W.hi :=
  (le_max_left ..).trans q.high

theorem Room.left (q : Room W x u r v m n w) : LabelMaterial.width u n w ≤ W.width := by
  apply le_trans _ q.wide
  rw [LabelMaterial.width, width_eq]
  omega

theorem Room.sort (q : Room W x u r v m n w) :
    StableLast.wordBits r n ≤ (W.env 0).width := by
  have := q.wide
  rw [StableLast.wordBits_eq_size]
  rw [width_eq] at this
  simp only [Window.env]
  omega

#print axioms plan
#print axioms space
#print axioms width
#print axioms window
#print axioms plan_end
#print axioms Room.sort

end CVPRelease.GroupBuild
