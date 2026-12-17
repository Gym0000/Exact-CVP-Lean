import ExactCVP.ReleaseOrientForkSparse

/-! # Polynomial bit cost at an arbitrary program limit -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

variable {W : Window} {P : Program} {s x y : State} {k j L b : ℕ} {E : Finset ℕ}

/-- One charged deterministic interval in the host. The span covers
all prefix operands as well as the elapsed RAM clock. -/
structure Paid (W : Window) (L : ℕ) (P : Program) (s y : State) (k : ℕ) (E : Finset ℕ) : Prop where
  span : Span W L P s y k
  live : y.halted = false
  written : WritePrefix P s k E

theorem Paid.join (a : Paid W L P s x k E) (d : Paid W L P x y j E) :
    Paid W L P s y (k+j) E :=
  ⟨a.span.join d.span, d.live, writePrefix_append a.span.run a.written d.written⟩

theorem Paid.frame (a : Paid W L P s y k E) : SameOutside E s.mem y.mem :=
  a.written.frame k le_rfl y (by rw [a.span.run, PMF.mem_support_pure_iff])

theorem Paid.charge (a : Paid W L P s y k E) (le : W.unit L * k ≤ b) :
    FlagImage.Local P s y b := by
  have one : 1 ≤ W.unit L := by unfold Window.unit price; omega
  exact ⟨⟨k, (Nat.le_mul_of_pos_left k one).trans le, a.span.run⟩,
    a.span.time.trans (Nat.add_le_add_left le _), a.live⟩

theorem pay {t : Text} {z : Memory} {post : Memory → Prop}
    (path : ExactRun W t s.mem z k E) (result : post z)
    (live : s.halted = false) (put : At P s.pc (fragment ctl (lowered t) s.pc))
    (bound : s.pc + (lowered t).size ≤ L) :
    ∃ y, Paid W L P s y k E ∧ y.pc = s.pc + (lowered t).size ∧ post y.mem := by
  obtain ⟨y, pc, running, out, span, _, writes, _⟩ :=
    path.placed (post := post) result P s rfl live put L bound
  exact ⟨y, ⟨span, running, writes⟩, pc, out⟩

private theorem plus_size (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.size_le.mp (le_max_left x.size y.size)
  have := Nat.size_le.mp (le_max_right x.size y.size)
  omega

private theorem times_size (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self y)

namespace Request

variable (r : Request m n)

/-- The exponential cutoff contributes only linearly to address widths. -/
theorem ceiling_size : r.ceiling.size ≤ r.F.size + 2*n + 4 := by
  have c : r.cutoff.size ≤ n+1 := by rw [cutoff, Nat.size_pow]; omega
  have d : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have := times_size r.cutoff n
  have := plus_size r.F (r.cutoff*n)
  have := plus_size (r.F+r.cutoff*n) r.cutoff
  have := plus_size (r.F+r.cutoff*n+r.cutoff) n
  unfold ceiling
  omega

def addressLimit (L : ℕ) := r.F.size + 2*n + 4 + L.size

theorem address_bound (L : ℕ) : addressBits (max r.ceiling L) ≤ r.addressLimit L := by
  change (max r.ceiling L).size ≤ _
  have := r.ceiling_size
  unfold addressLimit
  rcases le_total r.ceiling L with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

/-- Polynomial variables are dimensions and bit lengths only. L is any
bound on absolute PCs, including the end of the embedded program. -/
def wordLimit (k L : ℕ) :=
  11*(Spec.cvpBits r.B r.t).length + 4*(k+3+r.u.size+r.v.size) +
  n + r.c.q.size + r.c.h.size + r.u.size + r.v.size + r.addressLimit L + 15

def unitLimit (k L : ℕ) := 1 + 3*r.addressLimit L + (r.wordLimit k L + 1)^2

theorem word_bound (k L : ℕ) : ((r.window k).env L).width ≤ r.wordLimit k L := by
  have h := SparsePairs.word_bound r.ceiling L r.B r.t (k+1) r.u r.v
  have le : (max r.ceiling L).size ≤ r.addressLimit L := r.address_bound L
  change ScoreRAM.wordBound r.ceiling L (r.width k) m n ≤ _ at h
  unfold ScoreRAM.wordBound SparsePairs.wordLimit at h
  change n + r.c.q.size + r.c.h.size + r.u.size + r.v.size + 10 +
    (ScoreRAM.scoreWidth (r.width k) m n + 1) + (max r.ceiling L).size + 2 ≤ _
  unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth wordLimit
  omega

theorem price_bound (k L : ℕ) : (r.window k).unit L ≤ r.unitLimit k L :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (r.address_bound L)) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (r.word_bound k L) 1) 2)

def frontCost (k L : ℕ) := r.unitLimit k L * (5*n+24)
def poly (k L : ℕ) := r.unitLimit k L * (5*n+41+64*(m+1)*(n+1))
def sparseCost (k L : ℕ) := (r.count+1) * r.poly k L

theorem front_charge (k L : ℕ) :
    (r.window k).unit L * (r.frontTicks+1) ≤ r.frontCost k L :=
  Nat.mul_le_mul (r.price_bound k L) r.tick_bound

theorem tick_rate : r.sparseTicks ≤ (r.count+1) * (5*n+41+64*(m+1)*(n+1)) := by
  have a := r.tick_bound
  have b := SparsePairs.search_rate r.count m n
  have c : 5*n+41 ≤ (r.count+1)*(5*n+41) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.mul_add, show (r.count+1)*(64*(m+1)*(n+1)) = 64*((r.count+1)*(m+1)*(n+1)) by ring]
  unfold sparseTicks
  omega

theorem sparse_charge (k L : ℕ) : (r.window k).unit L * r.sparseTicks ≤ r.sparseCost k L := by
  apply (Nat.mul_le_mul (r.price_bound k L) r.tick_rate).trans
  unfold sparseCost poly
  exact le_of_eq (by ring)

theorem sparse_cap (small : r.Small) (k L : ℕ) :
    r.sparseCost k L ≤ (2^(n - hot r.c n) + 1) * r.poly k L :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ small)

end Request

variable {r : Request m n} {body : Text}

/-- The whole deterministic return includes the physical decision and
never needs even a specification for the untaken piece of code. -/
structure SparseReturn (r : Request m n) (body : Text) (k L : ℕ)
    (P : Program) (s y : State) : Prop where
  paid : Paid (r.window k) L P s y r.sparseTicks (writes r)
  pc : y.pc = exitPC body s.pc
  result : Searched r y.mem
  pre : PrefixIn (program body) s.mem r.sparseTicks (writes r)
  path : ExactRun (r.window k) (program body) s.mem y.mem r.sparseTicks (writes r)

theorem sparse_placed (a : Raw r s.mem) (fit : Width r k) (small : r.Small)
    (live : s.halted = false) (placed : At P s.pc (code body s.pc)) (limit : exitPC body s.pc ≤ L) :
    ∃ y, SparseReturn r body k L P s y := by
  obtain ⟨z, path, out⟩ := program_exact body a fit small
  rw [exit_eq] at limit
  obtain ⟨y, paid, pc, mem⟩ := pay (post := fun x => x = z) path rfl live placed limit
  exact ⟨y, paid, pc.trans (exit_eq ..).symm, mem.symm ▸ out, path.writes, mem.symm ▸ path⟩

theorem SparseReturn.at_prefix (h : SparseReturn r body k L P s y) (a : Raw r s.mem)
    (hj : j ≤ r.sparseTicks) (hx : x ∈ (run P j s).support) :
    SameOutside (writes r) s.mem x.mem ∧ Keep r.F s.mem x.mem ∧ Raw r x.mem ∧
      ∀ i ≥ r.stop, x.mem i = s.mem i := by
  have fr := h.paid.written.frame j hj x hx
  have keep := keep_writes a.layout fr
  exact ⟨fr, keep, a.keep keep, after_stop a.layout fr⟩

theorem SparseReturn.charged (h : SparseReturn r body k L P s y) :
    FlagImage.Local P s y (r.sparseCost k L) := h.paid.charge (r.sparse_charge k L)

theorem SparseReturn.clock (h : SparseReturn r body k L P s y) :
    y.time ≤ s.time + (r.xs.length*r.ys.length+1)*r.poly k L ∧
    y.time ≤ s.time + (2^(n - hot r.c n)+1)*r.poly k L :=
  ⟨h.charged.time, h.charged.time.trans (Nat.add_le_add_left (r.sparse_cap h.result.small k L) _)⟩

#print axioms Request.word_bound
#print axioms Request.sparse_charge
#print axioms sparse_placed
#print axioms SparseReturn.at_prefix
#print axioms SparseReturn.clock

end CVPRelease.OrientFork

