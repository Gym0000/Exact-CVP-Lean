import ExactCVP.ReleaseLeafPortsCode

/-! # The direct blocks, with input-dependent bit bounds -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

namespace Params

variable {x : Params} {m u : Memory} {T : ℕ}

theorem Regs.frame (h : x.Regs m) (f : SameOutside writes m u) : x.Regs u := by
  constructor
  all_goals rw [f _ (by rw [mem_writes]; decide)]
  all_goals first | exact h.children | exact h.sums | exact h.table | exact h.rank
                  | exact h.orig | exact h.free | exact h.rows | exact h.mat
                  | exact h.batch | exact h.cut | exact h.pairs | exact h.stride

theorem Static.frame (h : x.Static m) (f : SameOutside (PickTicket.writes ∪ finishWrites) m u) :
    x.Static u := by
  constructor
  all_goals rw [f _ (by decide)]
  all_goals first | exact h.count | exact h.sums | exact h.children | exact h.src
                  | exact h.zero | exact h.table | exact h.mat | exact h.rank | exact h.rows

theorem head_path (b : x.Fit) (h : x.Regs m) (T : ℕ) :
    ∃ u, Ticket.Path (x.W T) headWrites (block headOps) m u 9 [] ∧ x.Static u := by
  let w := x.W T
  have room : 257 < w.hi := b.high
  have wc : addressBits x.a.sums ≤ (w.env 0).width :=
    address_word ((Nat.le_add_right ..).trans b.last)
  have wn : addressBits x.N ≤ (w.env 0).width :=
    address_word ((Nat.le_add_left ..).trans b.last)
  have wt : addressBits x.a.table ≤ (w.env 0).width := address_word b.table
  have wm : addressBits x.a.mat ≤ (w.env 0).width := address_word b.mat
  have wr : addressBits x.a.rows ≤ (w.env 0).width := address_word b.rows
  have wf : addressBits x.a.free ≤ (w.env 0).width := address_word le_rfl
  have wd : addressBits x.n ≤ (w.env 0).width := PickTicket.data_nat
    (by change x.n.size ≤ x.width T; unfold width; omega)
  have wk : addressBits x.k ≤ (w.env 0).width := PickTicket.data_nat
    (by change x.k.size ≤ x.width T; unfold width; omega)
  have safe : safeBlock w headOps m := by
    simp [headOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.sums, h.children, h.table, h.mat, h.rank,
      h.rows, h.batch, h.free]
    omega
  have wrs : writesIn headWrites headOps m := by
    simp [headWrites, headOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block headOps safe wrs, ?_⟩
  constructor <;> simp [headOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.sums, h.children, h.table, h.mat, h.rank, h.rows, h.batch, h.free]

/-- Sum of bit lengths, with one carry bit. -/
theorem sum_bits (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 :=
  ScalarBounds.size_add (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem product_bits (a b : ℕ) : (a*b).size ≤ a.size + b.size :=
  ScalarBounds.size_mul le_rfl le_rfl

theorem lengths (x : Params) (pos : 0 < T) :
    x.p.size ≤ 3*x.orig.size ∧ (x.p+2).size ≤ 3*x.orig.size+3 ∧
    (x.front T).size ≤ 3*x.orig.size+3+T.size ∧
    x.back.size ≤ x.cut.size+x.stride.size ∧
    (x.length T).size ≤ 3*x.orig.size+T.size+x.cut.size+x.stride.size+4 ∧
    (x.dst T).size ≤ x.width T := by
  have cube : x.p.size ≤ 3*x.orig.size := by
    rw [p, pow_succ, pow_two]
    have := product_bits (x.orig*x.orig) x.orig
    have := product_bits x.orig x.orig
    omega
  have tries : (x.p+2).size ≤ 3*x.orig.size+3 := by
    have := sum_bits x.p 2
    have : Nat.size 2 = 2 := rfl
    omega
  have f := product_bits (x.p+2) (Nat.clog 2 T)
  have c := (Setup.size_self _).trans (PickTicket.clog_le_size pos)
  have first : (x.front T).size ≤ 3*x.orig.size+3+T.size := by unfold front; omega
  have last : x.back.size ≤ x.cut.size + x.stride.size := product_bits ..
  have total : (x.length T).size ≤ 3*x.orig.size+T.size+x.cut.size+x.stride.size+4 := by
    have := sum_bits (x.front T) x.back
    unfold length
    omega
  refine ⟨cube, tries, first, last, total, ?_⟩
  have := sum_bits x.a.free (x.length T)
  have := sum_bits (x.a.free + x.length T) x.n
  unfold dst vec width
  omega


/-- The cut and stride are multiplied even at cut zero. In particular
the bound on the stride operand does not come from the tape length. -/
theorem finish_path (b : x.Fit) (pos : 0 < T) (h : x.Regs m) (s : x.Static m)
    (wc : m 21 = (Nat.clog 2 T : ℤ)) :
    ∃ u, Ticket.Path (x.W T) finishWrites (block finishOps) m u 11 [] ∧ x.Computed T u := by
  let w := x.W T
  have room : 257 < w.hi := b.high
  have wide : x.width T ≤ (w.env 0).width := by
    change w.width ≤ _
    simp only [Window.env]
    omega
  obtain ⟨cube,tries,first,last,total,_⟩ := x.lengths pos
  have clog := (Setup.size_self _).trans (PickTicket.clog_le_size pos)
  have sq := product_bits x.orig x.orig
  have vs := sum_bits x.a.free (x.length T)
  have safe : safeBlock w finishOps m := by
    simp [finishOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.orig, s.src, s.rank, s.zero, h.cut, h.stride, wc]
    simp only [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Nat.cast_mul, ← Nat.cast_add, Setup.bits_nat, addressBits, FasterSVP.RAM.bitsN, show Nat.size 2 = 2 from rfl]
    simp only [length, front, back, p, pow_succ, pow_zero, one_mul, width] at cube tries first last total vs wide
    omega
  have wrs : writesIn finishWrites finishOps m := by
    simp [finishWrites, finishOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block finishOps safe wrs, ?_⟩
  constructor
  all_goals try constructor
  all_goals
    simp [finishOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.orig,
      s.src, s.rank, s.zero, h.cut, h.stride, wc, dst, vec, length, front, back, p, pow_succ]

#print axioms finish_path

end Params

#print axioms Params.head_path
#print axioms Params.lengths

end CVPRelease.LeafPorts
