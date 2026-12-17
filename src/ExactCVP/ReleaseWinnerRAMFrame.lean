import ExactCVP.ReleaseWinnerRAMLoop

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {u K w k n a : ℕ}
variable {key : Fin u → ℕ} {score : Fin u → ℤ} {i : Fin u}
variable {m v z : Mem}

/-- Local temporaries of a row, including the control word for conditional code. -/
def aux : Finset ℕ := insert ctl (rg 24 7)
def regs := Radix.motion ∪ aux

/-- Only offsets in the image of the physical key array are ever written. -/
def used (p : ℕ) (key : Fin u → ℕ) : Finset ℕ :=
  Finset.univ.image fun i => p + key i

def touched (B : Bases) (key : Fin u → ℕ) :=
  used B.last key ∪ used B.winner key ∪ used B.best key

def output (B : Bases) (n : ℕ) := insert 220 (aux ∪ rg B.out n)
def writes (B : Bases) (key : Fin u → ℕ) (n : ℕ) :=
  regs ∪ (touched B key ∪ output B n)
def capacity (B : Bases) (u K : ℕ) := regs ∪ insert 220 (buffers B u K)

theorem mem_motion : a ∈ Radix.motion ↔ a = 20 ∨ a = 21 ∨ a = 23 ∨ a = 256 := by
  simp [Radix.motion, show ctl = 256 from rfl]

theorem mem_aux : a ∈ aux ↔ a = 256 ∨ 24 ≤ a ∧ a < 31 := by
  simp [aux, show ctl = 256 from rfl]

theorem mem_regs : a ∈ regs ↔ a = 20 ∨ a = 21 ∨ 23 ≤ a ∧ a < 31 ∨ a = 256 := by
  rw [regs, Finset.mem_union, mem_motion, mem_aux]
  omega

theorem mem_output : a ∈ output B n ↔ a = 220 ∨ a ∈ aux ∨ B.out ≤ a ∧ a < B.out+n := by
  simp only [output, Finset.mem_insert, Finset.mem_union, mem_rg]

theorem mem_used {p : ℕ} : a ∈ used p key ↔ ∃ i, p + key i = a := by
  simp [used]

theorem used_mem (p : ℕ) (key : Fin u → ℕ) (i : Fin u) : p + key i ∈ used p key :=
  mem_used.mpr ⟨i, rfl⟩

theorem used_sub (p : ℕ) (fit : Fits K w key score) : used p key ⊆ rg p K := by
  intro j hj
  obtain ⟨i, rfl⟩ := mem_used.mp hj
  exact mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left (fit.keyLt i) p⟩

theorem touched_sub (B : Bases) (fit : Fits K w key score) : touched B key ⊆ tables B K :=
  Finset.union_subset_union (Finset.union_subset_union (used_sub _ fit) (used_sub _ fit))
    (used_sub _ fit)

theorem mem_tables : a ∈ tables B K ↔ B.last ≤ a ∧ a < B.last+K ∨
    B.winner ≤ a ∧ a < B.winner+K ∨ B.best ≤ a ∧ a < B.best+K := by
  simp only [tables, Finset.mem_union, mem_rg, or_assoc]

theorem mem_buffers : a ∈ buffers B u K ↔ a ∈ tables B K ∨ B.out ≤ a ∧ a < B.out+u := by
  rw [buffers, Finset.mem_union, mem_rg]

theorem Layout.high (lay : Layout W B u K) (h : a ∈ buffers B u K) : 256 < a := by
  have := lay.last.high
  have := lay.winner.high
  have := lay.best.high
  have := lay.out.high
  rw [mem_buffers, mem_tables] at h
  omega

theorem writes_sub (fit : Fits K w key score) (len : n ≤ u) :
    writes B key n ⊆ capacity B u K := by
  intro j hj
  simp only [writes, Finset.mem_union, mem_output] at hj
  simp only [capacity, Finset.mem_union, Finset.mem_insert, mem_buffers]
  rcases hj with r | h | h | h | h
  · exact .inl r
  · exact .inr (.inr (.inl (touched_sub _ fit h)))
  · exact .inr (.inl h)
  · exact .inl (Finset.mem_union_right _ h)
  · exact .inr (.inr (.inr (by omega)))

theorem avoid_tables {E : Finset ℕ} (lay : Layout W B u K) (sub : E ⊆ tables B K) :
    Avoids (aux ∪ E) := by
  have low (j : ℕ) (hj : j ≤ 256) : j ∉ E :=
    fun h => (Nat.not_lt.mpr hj) (lay.high (Finset.mem_union_left _ (sub h)))
  simp [Avoids, mem_aux, low]

theorem avoid_output (lay : Layout W B u K) (n : ℕ) : Avoids (output B n) := by
  have := lay.out.high
  simp only [Avoids, mem_output, mem_aux]
  omega

theorem frame_low (lay : Layout W B u K) (fr : SameOutside (capacity B u K) m v)
    (j : ℕ) (lo : 210 ≤ j) (hi : j ≤ 216) : v j = m j := by
  apply fr
  have ne : j ∉ buffers B u K := fun h => by have := lay.high h; omega
  simp only [capacity, Finset.mem_union, Finset.mem_insert, mem_regs, ne, or_false]
  omega

theorem Args.keep (h : Args m B u) (lay : Layout W B u K)
    (fr : SameOutside (capacity B u K) m v) : Args v B u := by
  have eq := frame_low lay fr
  exact ⟨(eq _ (by decide) (by decide)).trans h.rows, (eq _ (by decide) (by decide)).trans h.keys,
    (eq _ (by decide) (by decide)).trans h.scores, (eq _ (by decide) (by decide)).trans h.last,
    (eq _ (by decide) (by decide)).trans h.winner, (eq _ (by decide) (by decide)).trans h.best,
    (eq _ (by decide) (by decide)).trans h.out⟩

theorem frame_high (fr : SameOutside (capacity B u K) m v) (hi : 256 < a)
    (free : a ∉ buffers B u K) : v a = m a := by
  apply fr
  simp only [capacity, Finset.mem_union, Finset.mem_insert, mem_regs, free, or_false]
  omega

theorem Input.keep (h : Input B key score m) (lay : Layout W B u K)
    (fr : SameOutside (capacity B u K) m v) : Input B key score v := by
  refine ⟨h.args.keep lay fr, fun j => ?_, fun j => ?_⟩
  · have := lay.keys.high
    exact (frame_high fr (by omega) (Finset.disjoint_left.mp lay.keysFree
      (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left j.isLt _⟩))).trans (h.keys j)
  · have := lay.scores.high
    exact (frame_high fr (by omega) (Finset.disjoint_left.mp lay.scoresFree
      (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left j.isLt _⟩))).trans (h.scores j)

theorem motion_sub (B : Bases) (u K : ℕ) : Radix.motion ⊆ capacity B u K :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

theorem aux_sub (B : Bases) (u K : ℕ) : aux ⊆ capacity B u K :=
  Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

theorem inner_sub {E : Finset ℕ} (h : E ⊆ tables B K) :
    aux ∪ E ⊆ capacity B u K := by
  apply Finset.union_subset (aux_sub ..)
  intro j hj
  exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (h hj)))

theorem output_sub (B : Bases) (K : ℕ) (len : n ≤ u) :
    output B n ⊆ capacity B u K := by
  intro j hj
  rcases mem_output.mp hj with h | h | h
  · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl h))
  · exact aux_sub B u K h
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (mem_buffers.mpr (.inr (by omega))))

/-- All unused table offsets and all unfilled output cells retain their
entry values even for an intermediate state in a placed execution. -/
structure Preserved (B : Bases) (key : Fin u → ℕ) (K n : ℕ) (m v : Mem) : Prop where
  absent : ∀ j < K, (∀ i, key i ≠ j) →
    v (B.last+j) = m (B.last+j) ∧ v (B.winner+j) = m (B.winner+j) ∧ v (B.best+j) = m (B.best+j)
  tail : ∀ j, n ≤ j → j < u → v (B.out+j) = m (B.out+j)

theorem preserved (lay : Layout W B u K) (fit : Fits K w key score) (len : n ≤ u)
    (fr : SameOutside (writes B key n) m v) : Preserved B key K n m v := by
  have lo := lay.last.high
  have wo := lay.winner.high
  have bo := lay.best.high
  have oo := lay.out.high
  have lw := lay.lw
  have lb := lay.lb
  have wb := lay.wb
  unfold apart at lw lb wb
  have keep (j : ℕ) (hj : j ∈ tables B K) (no : j ∉ touched B key) : v j = m j := by
    have dest := Finset.disjoint_left.mp lay.dest hj
    rw [mem_rg] at dest
    have high := lay.high (Finset.mem_union_left _ hj)
    apply fr
    simp only [writes, Finset.mem_union, mem_regs, no, mem_output, mem_aux, false_or]
    omega
  constructor
  · intro j hj absent
    refine ⟨keep _ (mem_tables.mpr (by omega)) ?_, keep _ (mem_tables.mpr (by omega)) ?_,
      keep _ (mem_tables.mpr (by omega)) ?_⟩ <;>
      simp only [touched, Finset.mem_union, mem_used] <;>
      rintro ((⟨i,e⟩ | ⟨i,e⟩) | ⟨i,e⟩) <;> have := absent i <;> have := fit.keyLt i <;> omega
  · intro j lower upper
    have no : B.out+j ∉ touched B key := fun h => Finset.disjoint_left.mp lay.dest
      (touched_sub B fit h) (mem_rg.mpr (by omega))
    apply fr
    simp only [writes, Finset.mem_union, mem_regs, no, mem_output, mem_aux, false_or]
    omega

#print axioms used
#print axioms writes
#print axioms preserved

end CVPRelease.WinnerRAM
