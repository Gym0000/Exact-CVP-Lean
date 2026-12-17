import ExactCVP.ReleaseFullTileRowLoop

/-! # Padding one rectangular table

Each outer iteration advances a clamped cursor using the actual five
instructions of Chunks.advanceOps. Register 23 is now the destination
row number. The stride in 205 can be zero.
-/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


def startOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨22, by decide⟩ ⟨204, by decide⟩ ⟨203, by decide⟩,
   .mul ⟨21, by decide⟩ ⟨203, by decide⟩ ⟨20, by decide⟩,
   .const ⟨23, by decide⟩ 0]

def padBody : Text := .seq rowText (block Chunks.advanceOps)
def padText : Text := .seq (block startOps) (.whilePos ⟨21, by decide⟩ padBody)
def padTicks (T d : ℕ) := 4 + (T * (rowTicks d + 5 + 3) + 3)
def region (q n : ℕ) := Edge.controlWrites ∪ rg q n

theorem mem_region {i q n : ℕ} :
    i ∈ region q n ↔ ((20 ≤ i ∧ i < 30) ∨ i = 256) ∨ q ≤ i ∧ i < q+n := by
  simp only [region, Finset.mem_union, Edge.mem_controlWrites, mem_rg]

variable {W : Window} {m u : Memory} {a p q d T j : ℕ}
  {i : Fin (blocks a T)} {X : IntTable a d} {ha : 0 < a}

/-- The length and side bounds are independent of stride. -/
structure Space (W : Window) (p q a T d : ℕ) : Prop where
  high : 256 < p
  sep : p + a*d ≤ q
  upper : q + T*d ≤ W.hi
  len : a ≤ W.hi
  side : T ≤ W.hi

theorem Space.room (s : Space W p q a T d) : 256 < W.hi := by
  have := s.high
  have := s.sep
  have := s.upper
  omega

theorem start_exact (h : Space W p q a T d) (ha : 0 < a) (ht : 0 < T)
    (args : Chunks.Args m p q a T i.val) :
    ∃ u, ExactRun W (block startOps) m u 4 (rg 20 6) ∧
      Chunks.Live u T (Chunks.cursor i 0) 0 := by
  have hi := i.isLt.trans_le (Chunks.block_count_bounds ha ht).2
  have room := h.room
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (hi.le.trans h.len)
  have wt : addressBits T ≤ (W.env 0).width := address_word h.side
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W startOps m := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, args.index, args.size, wi, wt, w1]
    omega
  have writes : writesIn (rg 20 6) startOps m := by
    simp [startOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    args.index, args.size, Chunks.cursor_zero ha ht]

structure PadInput (p q : ℕ) (X : IntTable a d) (i : Fin (blocks a T)) (m : Memory) : Prop where
  args : Chunks.Args m p q a T i.val
  dim : m 205 = (d : ℤ)
  data : TableAt m p X

theorem PadInput.keep (h : PadInput p q X i m) (lay : Space W p q a T d)
    (fr : SameOutside (region q (T*d)) m u) : PadInput p q X i u := by
  have hp := lay.high
  have sep := lay.sep
  have reg (z : ℕ) (l : 200 ≤ z) (r : z ≤ 205) : u z = m z :=
    fr z (by rw [mem_region]; omega)
  refine ⟨⟨(reg 200 le_rfl (by decide)).trans h.args.source,
    (reg 201 (by decide) (by decide)).trans h.args.target,
    (reg 202 (by decide) (by decide)).trans h.args.length,
    (reg 203 (by decide) (by decide)).trans h.args.size,
    (reg 204 (by decide) (by decide)).trans h.args.index⟩,
    (reg 205 (by decide) le_rfl).trans h.dim, ?_⟩
  intro t r
  have := Edge.flat_bound t r
  exact (fr _ (by rw [mem_region]; omega)).trans (h.data t r)

structure Padding (p q : ℕ) (ha : 0 < a) (X : IntTable a d) (i : Fin (blocks a T))
    (j : ℕ) (m : Memory) : Prop where
  input : PadInput p q X i m
  live : Chunks.Live m j (Chunks.cursor i (T-j)) (T-j)
  copied : ∀ t : Fin T, t.val < T-j → RowAt m (q+t.val*d) (X (Split.index ha i t))

theorem Padding.control (h : Padding p q ha X i j m) (lay : Space W p q a T d) :
    Padding p q ha X i j (m.update ctl 1) := by
  have eq : ctl = 256 := rfl
  have hp := lay.high
  have sep := lay.sep
  have mem : ctl ∈ region q (T*d) := mem_region.mpr (.inl (.inr rfl))
  refine ⟨h.input.keep lay ((SameOutside.refl _ m).update mem 1), ?_, ?_⟩
  · constructor <;> simp [eq, Finsupp.update_apply, h.live.one, h.live.remaining, h.live.offset,
      h.live.pointer]
  · intro t ht r
    simp [eq, Finsupp.update_apply, show q+t.val*d+r.val ≠ 256 by omega, h.copied t ht r]

theorem low_subset (q n : ℕ) : rg 20 6 ⊆ region q n := by
  intro z hz
  rw [mem_rg] at hz
  rw [mem_region]
  omega

theorem Padding.step (h : Padding p q ha X i (j+1) m) (lay : Space W p q a T d)
    (wide : FitsTable (W.env 0).width X) (hj : j < T) :
    ∃ u, ExactRun W padBody m u (rowTicks d+5) (region q (T*d)) ∧ Padding p q ha X i j u := by
  let t : Fin T := ⟨T-(j+1),by omega⟩
  let r := Split.index ha i t
  have next : T-j = t.val+1 := by dsimp [t]; omega
  have hp := lay.high
  have sep := lay.sep
  have upper := lay.upper
  have rt := Edge.row_end r d
  have tt := Edge.row_end t d
  obtain ⟨v,row,out⟩ := row_exact hp (r.isLt.le.trans lay.len) (t.isLt.le.trans lay.side)
    (by omega) (by omega) h.live.one h.live.offset h.live.pointer h.input.args.source
    h.input.dim h.input.args.target (h.input.data r) (wide r)
  have sub : rowWrites (q+t.val*d) d ⊆ region q (T*d) := by
    intro z hz
    rw [mem_rowWrites] at hz
    rw [mem_region]
    omega
  have same (z : ℕ) (hz : 20 ≤ z) (hl : z < 24) : v z = m z :=
    row.frame z (by rw [mem_rowWrites]; omega)
  have live : Chunks.Live v (j+1) (Chunks.cursor i t.val) t.val :=
    ⟨(same 20 le_rfl (by decide)).trans h.live.one,
     (same 21 (by decide) (by decide)).trans h.live.remaining,
     (same 22 (by decide) (by decide)).trans h.live.offset,
     (same 23 (by decide) (by decide)).trans h.live.pointer⟩
  have start := row.enlarge sub
  obtain ⟨u,adv,done⟩ := Chunks.advance_exact ha i lay.room lay.len (hj.trans_le lay.side)
    (t.isLt.trans_le lay.side) (h.input.keep lay start.frame).args.length live
  have tail : ExactRun W (block Chunks.advanceOps) v u 5 (rg 20 6) :=
    ⟨adv.steps,adv.frame,adv.writes⟩
  have full := start.seq (tail.enlarge (low_subset q (T*d)))
  refine ⟨u,full,h.input.keep lay full.frame,by rw [next]; exact done,?_⟩
  intro k hk l
  rw [adv.frame _ (by rw [mem_rg]; omega)]
  by_cases sameRow : k = t
  · subst k
    exact out l
  · have lt : k.val < t.val := by
      have ne : k.val ≠ t.val := fun e => sameRow (Fin.ext e)
      omega
    have le := Nat.mul_le_mul_right d lt
    rw [Nat.succ_mul] at le
    exact (row.frame _ (by rw [mem_rowWrites]; omega)).trans (h.copied k lt l)

#print axioms padText
#print axioms Padding.step

/-- Exactly T row rounds, including every repeated final row. -/
theorem pad_exact (ha : 0 < a) (ht : 0 < T) (lay : Space W p q a T d)
    (input : PadInput p q X i m) (wide : FitsTable (W.env 0).width X) :
    ∃ u, ExactRun W padText m u (padTicks T d) (region q (T*d)) ∧
      TableAt u q (X ∘ Split.index ha i) := by
  obtain ⟨v,init,live⟩ := start_exact lay ha ht (i := i) input.args
  have start := init.enlarge (low_subset q (T*d))
  have first : Padding p q ha X i T v := by
    refine ⟨input.keep lay start.frame, by rw [Nat.sub_self]; exact live, ?_⟩
    intro k hk
    omega
  obtain ⟨u,loop,done,_⟩ := ExactRun.countdown (r := 21) (b := padBody)
    (I := Padding p q ha X i) (E := region q (T*d)) (ticks := rowTicks d+5)
    lay.room (mem_region.mpr (.inl (.inr rfl))) lay.side
    (fun _ _ inv => inv.live.remaining) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.step lay wide hj) first
  exact ⟨u,start.seq loop,fun t => done.copied t t.isLt⟩

theorem pad_run (ha : 0 < a) (ht : 0 < T) (lay : Space W p q a T d)
    (input : PadInput p q X i m) (wide : FitsTable (W.env 0).width X) :
    Runs W padText m (padTicks T d) (region q (T*d))
      (fun u => PadInput p q X i u ∧ TableAt u q (X ∘ Split.index ha i)) := by
  obtain ⟨_,path,out⟩ := pad_exact ha ht lay input wide
  exact path.runs ⟨input.keep lay path.frame,out⟩

#print axioms pad_run

end CVPRelease.FullTile
