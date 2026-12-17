import ExactCVP.ReleaseIncumbentCode

/-! # Resident memory, widths and the score invariant -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {a b c d T X Y Z w : ℕ} {W : Window} {m u : Memory}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}
    {p : TripleIndex a b c} {q : Option (TripleIndex a b c)} {o : Option (Coord T)}

/-- Bit budget for every suffix sum. -/
def keyWidth (w d : ℕ) := 2*w + 4 + d.size

structure Fits (J : Split.IntInput a b c d) (w : ℕ) : Prop where
  x : Edge.FitsTable w J.x
  y : Edge.FitsTable w J.y
  z : Edge.FitsTable w J.z

structure High (X Y Z : ℕ) : Prop where
  x : 256 < X
  y : 256 < Y
  z : 256 < Z

/-- Exclusive endpoints. All three tables are read-only and can overlap. -/
structure Layout (W : Window) (a b c d T X Y Z w : ℕ) : Prop where
  high : High X Y Z
  xe : X + a*d ≤ W.hi
  ye : Y + b*d ≤ W.hi
  ze : Z + c*d ≤ W.hi
  al : a ≤ W.hi
  bl : b ≤ W.hi
  cl : c ≤ W.hi
  dl : d ≤ W.hi
  tl : T ≤ W.hi
  width : keyWidth w d + 1 ≤ (W.env 0).width

theorem Layout.room (h : Layout W a b c d T X Y Z w) : 256 < W.hi :=
  h.high.x.trans_le ((Nat.le_add_right ..).trans h.xe)

structure Args (d X Y Z : ℕ) (g : Split.BlockId a b c T) (m : Memory) : Prop where
  aLen : m 130 = (a : ℤ)
  bLen : m 131 = (b : ℤ)
  cLen : m 132 = (c : ℤ)
  dim : m 133 = (d : ℤ)
  side : m 134 = (T : ℤ)
  xb : m 135 = (X : ℤ)
  yb : m 136 = (Y : ℤ)
  zb : m 137 = (Z : ℤ)
  gx : m 138 = g.1.val
  gy : m 139 = g.2.1.val
  gz : m 140 = g.2.2.val

structure Rows (J : Split.IntInput a b c d) (X Y Z : ℕ) (m : Memory) : Prop where
  x : Edge.TableAt m X J.x
  y : Edge.TableAt m Y J.y
  z : Edge.TableAt m Z J.z

/-- No condition at all on 142–145 in the empty state. -/
def Cached (J : Split.IntInput a b c d) : Option (TripleIndex a b c) → Memory → Prop
  | none, s => s 141 = 0
  | some t, s => s 141 = 1 ∧ s 142 = t.1.val ∧ s 143 = t.2.1.val ∧
      s 144 = t.2.2.val ∧ s 145 = J.cost t

structure Input (J : Split.IntInput a b c d) (X Y Z : ℕ) (g : Split.BlockId a b c T)
    (q : Option (TripleIndex a b c)) (o : Option (Coord T)) (m : Memory) : Prop where
  args : Args d X Y Z g m
  rows : Rows J X Y Z m
  result : BlockABI.Result m o
  cache : Cached J q m

theorem Args.keep (h : Args d X Y Z g m) (fr : SameOutside writes m u) :
    Args d X Y Z g u := by
  obtain ⟨ha,hb,hc,hd,ht,hx,hy,hz,h1,h2,h3⟩ := h
  constructor <;> apply Eq.trans (fr _ (by rw [mem_writes]; omega)) <;> assumption

theorem Rows.keep (h : Rows J X Y Z m) (high : High X Y Z) (fr : SameOutside writes m u) :
    Rows J X Y Z u := by
  obtain ⟨hx,hy,hz⟩ := high
  exact ⟨fun i j => (fr _ (by rw [mem_writes]; omega)).trans (h.x i j),
    fun i j => (fr _ (by rw [mem_writes]; omega)).trans (h.y i j),
    fun i j => (fr _ (by rw [mem_writes]; omega)).trans (h.z i j)⟩

theorem keep_result (h : BlockABI.Result m o) (fr : SameOutside writes m u) :
    BlockABI.Result u o := by
  have eq (i : ℕ) (lo : 250 ≤ i) (hi : i ≤ 253) := fr i (by rw [mem_writes]; omega)
  cases o <;> simp only [BlockABI.Result, eq 250 (by decide) (by decide),
    eq 251 (by decide) (by decide), eq 252 (by decide) (by decide),
    eq 253 (by decide) (by decide)] at h ⊢ <;> exact h

theorem Cached.keep (h : Cached J q m) (fr : SameOutside scratch m u) : Cached J q u := by
  cases q with
  | none => exact (fr 141 (by decide)).trans h
  | some t =>
    obtain ⟨b₀,x,y,z,k⟩ := h
    exact ⟨(fr 141 (by decide)).trans b₀, (fr 142 (by decide)).trans x,
      (fr 143 (by decide)).trans y, (fr 144 (by decide)).trans z, (fr 145 (by decide)).trans k⟩

theorem Input.keep {p' : Option (TripleIndex a b c)} (h : Input J X Y Z g q o m) (high : High X Y Z)
    (fr : SameOutside writes m u) (out : Cached J p' u) :
    Input J X Y Z g p' o u :=
  ⟨h.args.keep fr, h.rows.keep high fr, keep_result h.result fr, out⟩

/-- The arithmetic is signed up to and including the last addition before squaring. -/
def square (x y z : ℤ) := (x + y + z) * (x + y + z)

theorem square_bits {x y z : ℤ} (hx : bits x ≤ w) (hy : bits y ≤ w) (hz : bits z ≤ w) :
    bits (x+y) ≤ w+1 ∧ bits (x+y+z) ≤ w+2 ∧ bits (square x y z) ≤ 2*w+4 := by
  have hp := bits_add_bound _ _ hx hy
  have hs := bits_add_bound _ _ hp (hz.trans (Nat.le_succ _))
  exact ⟨hp, hs, (bits_mul_bound ..).trans (by omega)⟩

noncomputable def suffix (J : Split.IntInput a b c d) (p : TripleIndex a b c) (k : ℕ) : ℤ :=
  ∑ r : Fin d with k ≤ r.val, square (J.x p.1 r) (J.y p.2.1 r) (J.z p.2.2 r)

theorem suffix_start (J : Split.IntInput a b c d) (p : TripleIndex a b c) :
    suffix J p d = 0 := by simp [suffix, Nat.not_le_of_gt (Fin.isLt _)]

theorem suffix_step (J : Split.IntInput a b c d) (p : TripleIndex a b c) (i : Fin d) :
    suffix J p i.val = square (J.x p.1 i) (J.y p.2.1 i) (J.z p.2.2 i) + suffix J p (i.val+1) := by
  let s := Finset.univ.filter fun r : Fin d => i.val+1 ≤ r.val
  have cut : (Finset.univ.filter fun r : Fin d => i.val ≤ r.val) = insert i s := by
    ext r
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold suffix
  rw [cut, Finset.sum_insert (by simp [s] : i ∉ s)]

theorem suffix_end (J : Split.IntInput a b c d) (p : TripleIndex a b c) :
    suffix J p 0 = J.cost p := by simp [suffix, J.cost_eq, square, pow_two]

theorem Fits.suffix_bits (h : Fits J w) (p : TripleIndex a b c) (k : ℕ) :
    bits (suffix J p k) ≤ keyWidth w d := by
  let s := Finset.univ.filter fun r : Fin d => k ≤ r.val
  have card : s.card ≤ d := by simpa using Finset.card_le_univ s
  apply Nat.size_le.mpr
  rw [keyWidth, pow_add]
  calc
    _ ≤ ∑ r ∈ s, (square (J.x p.1 r) (J.y p.2.1 r) (J.z p.2.2 r)).natAbs :=
      Int.natAbs_sum_le s _
    _ ≤ ∑ _r ∈ s, 2^(2*w+4) := Finset.sum_le_sum fun r _ =>
      (Nat.size_le.mp (square_bits (h.x _ r) (h.y _ r) (h.z _ r)).2.2).le
    _ = 2^(2*w+4) * s.card := by simp [Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (card.trans_lt (Nat.lt_size_self d)) (by positivity)

theorem Fits.cost_bits (h : Fits J w) (p : TripleIndex a b c) :
    bits (J.cost p) ≤ keyWidth w d := by
  rw [← suffix_end]
  exact h.suffix_bits _ _

#print axioms Fits.cost_bits
#print axioms Input.keep

end CVPRelease.Incumbent
