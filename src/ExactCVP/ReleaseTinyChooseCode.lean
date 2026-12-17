import ExactCVP.ReleaseTinyChooseOrder

/-!
# Fixed returning selector and enumeration handoff

Only the three signed input intervals and seven registers have specified
contents. In particular the entire score interval may contain old data.
The three inputs may appear in any order, with gaps or touching endpoints.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Split (IntTable)
open Edge (RowAt TableAt RegionFits Fits FitsTable)

variable {m n k p q a out w : ℕ} {s b : LinftySVP.Algorithm.Memory} {W : Window}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}

/-- Copy m, n, xbase and ybase into the scoring interface. The other
three ports are already in place. Register 25 is local to the scorer. -/
def adaptOps : Ops :=
  [.const ⟨25, by decide⟩ 1,
   .mul ⟨210, by decide⟩ ⟨241, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨211, by decide⟩ ⟨240, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨212, by decide⟩ ⟨250, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨213, by decide⟩ ⟨251, by decide⟩ ⟨25, by decide⟩]

/-- Convert the returned ID to a pointer and publish the next free word. -/
def publishOps : Ops :=
  [.mul ⟨202, by decide⟩ ⟨33, by decide⟩ ⟨211, by decide⟩,
   .add ⟨202, by decide⟩ ⟨214, by decide⟩ ⟨202, by decide⟩,
   .add ⟨204, by decide⟩ ⟨216, by decide⟩ ⟨215, by decide⟩]

def text : Text := .seq (.seq (block adaptOps) ScoreRAM.selectText) (block publishOps)

def program (pc : ℕ) : LinftySVP.Algorithm.Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem size : (lowered text).size = 71 := rfl
theorem length (pc : ℕ) : (program pc).length = 71 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, size]

def ticks (m n k : ℕ) := 5 + ScoreRAM.selectTicks k m n + 3

theorem ticks_eq (m n k : ℕ) (pos : 0 < k) :
    ticks m n k = k * (m * (10*n + 17) + 24) + 11 := by
  rw [ticks, ScoreRAM.selectTicks, (ScoreRAM.table_rate k m n).1, ScoreRAM.minTicks]
  have eq : (k-1)*11 + 11 = k*11 := by omega
  ring_nf at eq ⊢
  omega

def budget (m n k : ℕ) := k * (m * (10*n + 17) + 35)

theorem rate (m n k : ℕ) (pos : 0 < k) : ticks m n k ≤ budget m n k := by
  rw [ticks_eq _ _ _ pos, budget, Nat.mul_add k _ 24, Nat.mul_add k _ 35]
  omega

/-- Exclusive upper endpoints, with no initialized scratch region. -/
structure Layout (p q a out m n k : ℕ) : Prop where
  xHigh : 258 ≤ p
  yHigh : 258 ≤ q
  coeffHigh : 258 ≤ a
  xy : p + m*n ≤ q ∨ q + m ≤ p
  xz : p + m*n ≤ a ∨ a + k*n ≤ p
  yz : q + m ≤ a ∨ a + k*n ≤ q
  xEnd : p + m*n ≤ out
  yEnd : q + m ≤ out
  coeffEnd : a + k*n ≤ out

theorem Layout.of_chain (hp : 258 ≤ p) (hx : p + m*n ≤ q)
    (hy : q + m ≤ a) (hz : a + k*n ≤ out) : Layout p q a out m n k :=
  ⟨hp, by omega, by omega, .inl hx, .inl (by omega), .inl hy, by omega, by omega, hz⟩

theorem Layout.high (l : Layout p q a out m n k) : 258 ≤ out :=
  l.coeffHigh.trans ((Nat.le_add_right ..).trans l.coeffEnd)

theorem Layout.disjoint (l : Layout p q a out m n k) :
    Disjoint (rg p (m*n)) (rg q m) ∧ Disjoint (rg p (m*n)) (rg a (k*n)) ∧
      Disjoint (rg q m) (rg a (k*n)) :=
  ⟨apart_disjoint l.xy, apart_disjoint l.xz, apart_disjoint l.yz⟩

theorem Layout.scoring (l : Layout p q a out m n k) (limit : out+k ≤ W.hi) :
    ScoreRAM.TableLayout W p q a out m n k := by
  have top : out ≤ W.hi := (Nat.le_add_right ..).trans limit
  exact ⟨l.xHigh, l.yHigh, l.coeffHigh, l.high, l.xEnd.trans top, l.yEnd.trans top,
    l.coeffEnd.trans top, limit, apart_disjoint (.inl l.xEnd),
    apart_disjoint (.inl l.yEnd), apart_disjoint (.inl l.coeffEnd)⟩

/-- Register values on return from enumeration. -/
structure Ports (p q a out m n k : ℕ) (s : LinftySVP.Algorithm.Memory) : Prop where
  cols : s 240 = (n : ℤ)
  rows : s 241 = (m : ℤ)
  matrix : s 250 = (p : ℤ)
  target : s 251 = (q : ℤ)
  coeff : s 214 = (a : ℤ)
  count : s 215 = (k : ℤ)
  scores : s 216 = (out : ℤ)

structure Handoff (p q a out : ℕ) (X : IntTable m n) (y : Fin m → ℤ) (Z : IntTable k n)
    (s : LinftySVP.Algorithm.Memory) : Prop where
  ports : Ports p q a out m n k s
  matrix : TableAt s p X
  target : RowAt s q y
  coeff : TableAt s a Z

/-- Exactly the three input widths, measured before the first instruction. -/
def measured (s : LinftySVP.Algorithm.Memory) (p q a m n k : ℕ) :=
  max (ShortestRAM.widthAt s p (m*n))
    (max (ShortestRAM.widthAt s q m) (ShortestRAM.widthAt s a (k*n)))

theorem measured_le :
    measured s p q a m n k ≤ w ↔
      RegionFits s p (m*n) w ∧ RegionFits s q m w ∧ RegionFits s a (k*n) w := by
  simp only [measured, max_le_iff, ShortestRAM.widthAt_le]

theorem Handoff.fits (h : Handoff p q a out X y Z s) (hw : measured s p q a m n k ≤ w) :
    FitsTable w X ∧ Fits w y ∧ FitsTable w Z := by
  obtain ⟨hx, hy, hz⟩ := measured_le.mp hw
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [← h.matrix i j]
    exact hx.rows i j
  · intro i
    rw [← h.target i]
    exact hy i.val i.isLt
  · intro i j
    rw [← h.coeff i j]
    exact hz.rows i j

def writes (out k : ℕ) := ScoreRAM.selectWrites out k ∪ insert 204 (rg 210 4)

theorem mem_writes {r : ℕ} :
    r ∈ writes out k ↔
      (20 ≤ r ∧ r < 38) ∨ r = 202 ∨ r = 204 ∨ (210 ≤ r ∧ r < 214) ∨
      r = 220 ∨ r = 256 ∨ (out ≤ r ∧ r < out+k) := by
  rw [writes, Finset.mem_union, ScoreRAM.mem_selectWrites, Finset.mem_insert, mem_rg]
  omega

theorem space (high : 258 ≤ out) : (writes out k).card = k + 26 := by
  have sep : Disjoint (ScoreRAM.selectWrites out k) (insert 204 (rg 210 4)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rw [ScoreRAM.mem_selectWrites] at hi
    rw [Finset.mem_insert, mem_rg] at hj
    omega
  rw [writes, Finset.card_union_of_disjoint sep, ScoreRAM.select_space high,
    show (insert 204 (rg 210 4)).card = 5 by decide]

/-- In addition to the source buffers, all high gaps, the enumeration
ports and the entire caller register bank survive at every prefix. -/
structure Preserved (out k : ℕ) (s b : LinftySVP.Algorithm.Memory) : Prop where
  frame : SameOutside (writes out k) s b
  caller : ∀ r, 240 ≤ r → r ≤ 255 → b r = s r
  descriptor : ∀ r, 214 ≤ r → r ≤ 216 → b r = s r
  below : ∀ r, 257 ≤ r → r < out → b r = s r
  above : ∀ r, out+k ≤ r → b r = s r

theorem preserved (high : 258 ≤ out) (fr : SameOutside (writes out k) s b) :
    Preserved out k s b := by
  refine ⟨fr, ?_, ?_, ?_, ?_⟩
  all_goals intros; apply fr; rw [mem_writes]; omega

theorem Handoff.keep (h : Handoff p q a out X y Z s) (l : Layout p q a out m n k)
    (fr : SameOutside (writes out k) s b) : Handoff p q a out X y Z b := by
  have keep := preserved l.high fr
  have reg := keep.caller
  have desc := keep.descriptor
  have stay {d u : ℕ} {v : Fin d → ℤ} (lo : 258 ≤ u) (hi : u+d ≤ out)
      (data : RowAt s u v) : RowAt b u v :=
    fun i => (keep.below _ (by omega) (by omega)).trans (data i)
  exact ⟨⟨(reg 240 (by decide) (by decide)).trans h.ports.cols,
    (reg 241 (by decide) (by decide)).trans h.ports.rows,
    (reg 250 (by decide) (by decide)).trans h.ports.matrix,
    (reg 251 (by decide) (by decide)).trans h.ports.target,
    (desc 214 (by decide) (by decide)).trans h.ports.coeff,
    (desc 215 (by decide) (by decide)).trans h.ports.count,
    (desc 216 (by decide) (by decide)).trans h.ports.scores⟩,
    Edge.tableAt_iff_flat.mpr (stay l.xHigh l.xEnd (Edge.tableAt_iff_flat.mp h.matrix)),
    stay l.yHigh l.yEnd h.target,
    Edge.tableAt_iff_flat.mpr (stay l.coeffHigh l.coeffEnd (Edge.tableAt_iff_flat.mp h.coeff))⟩

#print axioms adaptOps
#print axioms publishOps
#print axioms text
#print axioms program
#print axioms clean
#print axioms size
#print axioms length
#print axioms ticks_eq
#print axioms rate
#print axioms Layout.of_chain
#print axioms Layout.high
#print axioms Layout.disjoint
#print axioms Layout.scoring
#print axioms measured_le
#print axioms Handoff.fits
#print axioms mem_writes
#print axioms space
#print axioms preserved
#print axioms Handoff.keep

end CVPRelease.TinyChoose
