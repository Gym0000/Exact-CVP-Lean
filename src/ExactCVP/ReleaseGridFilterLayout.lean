import ExactCVP.ReleaseGridFilterText

/-! # Resident data, separation and a common window for all calls -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

/-- No restriction on contents beyond the two resident regions.
They may occur in either order before the frontier. -/
structure Layout (a p b n j : ℕ) : Prop where
  cacheHigh : 257 ≤ a
  gridHigh : 257 ≤ p
  cacheEnd : a + CacheRAM.cells n ≤ b
  gridEnd : p + 2*j ≤ b

structure Source (a : ℕ) (C : Cache n) (p : ℕ) (qs : List Width) (u : Memory) : Prop where
  rank : u 205 = (n : ℤ)
  base : u 210 = (a : ℤ)
  resident : Materialized a C u
  table : WordsAt u p (pack qs)

structure Ports (p j d : ℕ) (u : Memory) : Prop where
  grid : u 110 = (p : ℤ)
  size : u 111 = (j : ℤ)
  depth : u 120 = (d : ℤ)

structure Input (a : ℕ) (C : Cache n) (p b d : ℕ) (qs : List Width) (u : Memory) : Prop where
  src : Source a C p qs u
  ports : Ports p qs.length d u
  free : u 212 = (b : ℤ)

structure Cursor (p j b k d : ℕ) (u : Memory) : Prop where
  ptr : u 112 = (p : ℤ)
  left : u 113 = (j : ℤ)
  dest : u 114 = (b : ℤ)
  count : u 115 = (k : ℤ)
  one : u 116 = 1
  threshold : u 117 = ((16*d : ℕ) : ℤ)
  zero : u 211 = 0

theorem Cursor.frame (h : Cursor p j b k d u)
    (f : ∀ i, (112 ≤ i ∧ i ≤ 117) ∨ i = 211 → v i = u i) : Cursor p j b k d v :=
  ⟨(f _ (by decide)).trans h.ptr, (f _ (by decide)).trans h.left,
   (f _ (by decide)).trans h.dest, (f _ (by decide)).trans h.count,
   (f _ (by decide)).trans h.one, (f _ (by decide)).trans h.threshold,
   (f _ (by decide)).trans h.zero⟩

theorem Cursor.transfer (h : Cursor p j b k d u) : Cursor p j b k d (u.update ctl 1) :=
  h.frame fun i hi => by
    rw [Finsupp.update_apply, ite_eq_right (show i ≠ ctl by change i ≠ 256; omega)]

theorem Layout.high (l : Layout a p b n j) : 257 ≤ b := by
  have := l.gridHigh
  have := l.gridEnd
  omega

theorem away (hb : 257 ≤ b) (hr : r = 105 ∨ r = 110 ∨ r = 111 ∨ r = 120 ∨ r = 205 ∨
    r = 210 ∨ (220 ≤ r ∧ r ≤ 255) ∨ 257 ≤ r ∧ r < b ∨ b+2*k ≤ r) :
    r ∉ writes b k := by
  rw [mem_writes]
  rintro (e|e|e)
  · omega
  · have := scratch_bound e
    omega
  · omega

theorem Ports.frame (h : Ports p j d u) (hb : 257 ≤ b) (f : SameOutside (writes b k) u v) :
    Ports p j d v :=
  ⟨(f _ (away hb (by omega))).trans h.grid, (f _ (away hb (by omega))).trans h.size,
    (f _ (away hb (by omega))).trans h.depth⟩

theorem Source.frame (h : Source a C p qs u) (l : Layout a p b n qs.length)
    (f : SameOutside (writes b k) u v) : Source a C p qs v := by
  have ha := l.cacheHigh
  have hp := l.gridHigh
  have endp := l.gridEnd
  have enda := l.cacheEnd
  unfold CacheRAM.cells at enda
  have stay (i : ℕ) (lo : a ≤ i) (hi : i < b) : v i = u i := f _ (away l.high (by omega))
  refine ⟨(f _ (away l.high (by omega))).trans h.rank, (f _ (away l.high (by omega))).trans h.base,
    ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, h.resident.positive⟩,
    wordsAt_frame h.table f ?_⟩
  · have := Nat.mul_le_mul_right n (show i.val + 1 ≤ n from i.isLt)
    rw [Nat.succ_mul] at this
    exact (stay _ (by omega) (by omega)).trans (h.resident.entries i j)
  · rw [stay, h.resident.target] <;> unfold CacheRAM.targets <;> omega
  · rw [stay, h.resident.diag] <;> unfold CacheRAM.diagonals CacheRAM.targets <;> omega
  · rw [stay, h.resident.prev] <;>
      unfold CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets <;> omega
  · rw [stay, h.resident.den] <;>
      unfold CacheRAM.denominator CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets <;> omega
  · apply Finset.disjoint_left.mpr
    intro i hi mem
    rw [mem_rg, GridRAM.pack_length] at mem
    exact away l.high (by omega) hi

theorem Source.split (h : Source a C p (q :: qs) u) :
    PairAt u p q ∧ Source a C (p+2) qs u := by
  have table : WordsAt u p ((q.1 : ℤ) :: (q.2 : ℤ) :: pack qs) := h.table
  rw [wordsAt_cons, wordsAt_cons] at table
  exact ⟨⟨table.1, table.2.1⟩, h.rank, h.base, h.resident, table.2.2⟩

/-- Only the maximum raw field length is needed. -/
def fields (C : Cache n) (qs : List Width) : ℕ :=
  qs.foldr (fun q b => max (WindowStep.inputBits C (fraction q)) b) 0

theorem field_le (C : Cache n) (hq : q ∈ qs) :
    WindowStep.inputBits C (fraction q) ≤ fields C qs := by
  induction qs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mem_cons] at hq
    change _ ≤ max _ (fields C xs)
    rcases hq with rfl | mem
    · exact le_max_left ..
    · exact le_max_of_le_right (ih mem)

def window (a b d : ℕ) (C : Cache n) (qs : List Width) : Window :=
  ⟨258, max (WindowStep.ceiling a n 0) (max (b+2*qs.length) (16*d)),
    WindowStep.dataBudget (fields C qs) (ScalarBounds.bits n), by decide⟩

structure Room (W : Window) (a : ℕ) (C : Cache n) (p b k d : ℕ) (qs : List Width) : Prop where
  lay : Layout a p b n qs.length
  capacity : b+2*qs.length ≤ W.hi
  depth : 16*d ≤ W.hi
  count : k ≤ b
  fits : ∀ q ∈ qs, WindowStep.Room W a 0 C (fraction q) (WindowStep.allowance C 0 (fraction q))

theorem tight (l : Layout a p b n qs.length) (C : Cache n) (d : ℕ) :
    Room (window a b d C qs) a C p b 0 d qs := by
  unfold window
  refine ⟨l, le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..),
    Nat.zero_le _, fun q hq => ⟨le_max_left .., ?_, le_rfl⟩⟩
  apply (WindowStep.width_bound a 0 C (fraction q)).trans
  change _ ≤ WindowStep.dataBudget (fields C qs) _
  have := field_le C hq
  unfold WindowStep.dataBudget WindowStep.width
  omega

theorem Room.top (l : Room W a C p b k d qs) : 256 < W.hi := by
  have := l.lay.high
  have := l.capacity
  omega

theorem Room.rank (l : Room W a C p b k d qs) : n ≤ W.hi := by
  have := l.lay.cacheEnd
  unfold CacheRAM.cells at this
  have := l.capacity
  omega

theorem Room.next (l : Room W a C p b k d (q :: qs)) (hj : j ≤ 1) :
    Room W a C (p+2) (b+2*j) (k+j) d qs := by
  obtain ⟨⟨ha,hp,ca,gr⟩, cap, dep, cnt, fit⟩ := l
  rw [List.length_cons] at gr cap
  refine ⟨⟨ha, by omega, by omega, by omega⟩, by omega, dep, by omega,
    fun x hx => fit x (List.mem_cons_of_mem _ hx)⟩

#print axioms window
#print axioms Source.frame
#print axioms tight

end CVPRelease.GridFilter
