import ExactCVP.ReleaseDebitRun

/-! # Relocation and physical bit cost of a single debit -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {w : Window} {c : Schedule} {n v Q B : ℕ} {row : ℕ × ℕ} {m u : Memory}
variable {P : Program} {s : State} {j : ℕ}

def window (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ) :=
  localWindow n (countBits (width c v row Q)) 257

/-- B bounds data bit lengths and p is the entry program counter bit length.
Nine bits cover all local addresses and seven extra bits cover relocation. -/
def timeBound (n B p : ℕ) := TileCount.bitCost n (countBits B) 9 p (fuel n)

theorem timeBound_eq (n B p : ℕ) :
    timeBound n B p =
      (1 + 3 * (9+p+7) + (n + 4*(B+1) + 10 + (9+p+7) + 2 + 1)^2) * (2*n+33) := rfl

theorem timeBound_mono {p p' B' : ℕ} (h : B ≤ B') (hp : p ≤ p') :
    timeBound n B p ≤ timeBound n B' p' := by
  rw [timeBound_eq, timeBound_eq]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2))

/-- The caller may reserve a larger window. The smaller span in the certificate
keeps all costs independent of unused address space or old scratch contents. -/
theorem certify (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (i : Input c n v row Q m) :
    TileCount.Certificate w program m n (countBits B) 257 (fuel n) footprint
      (Result c n v row Q) :=
  TileCount.certify r r.bank (by rw [size]; decide)
    (program_run ⟨by change 256 < 257; decide, le_rfl⟩ fit i)

/-- Includes the count words, the entire gate bank, all dedup metadata and
all high cells at every instruction clock, including the return. -/
def Preserved (P : Program) (s : State) (j : ℕ) : Prop :=
  ∀ k ≤ j, ∀ z ∈ (run P k s).support,
    SameOutside footprint s.mem z.mem ∧
    z.mem 22 = s.mem 22 ∧
    (∀ a, 132 ≤ a → a ≤ 134 → z.mem a = s.mem a) ∧
    (∀ a, 138 ≤ a → a ≠ 256 → z.mem a = s.mem a)

theorem prefix_preserved (pre : WritePrefix P s j footprint) : Preserved P s j := by
  intro k le z hz
  have fr := pre.frame k le z hz
  exact ⟨fr, fr _ (by rw [mem_footprint]; omega),
    fun _ _ _ => fr _ (by rw [mem_footprint]; omega),
    fun _ _ _ => fr _ (by rw [mem_footprint]; omega)⟩

/-- A call fixes its output memory and actual step count before choosing a
host program, caller state or placement. The local span controls every operand. -/
structure Call (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ)
    (m u : Memory) (j : ℕ) : Prop where
  input : Input c n v row Q m
  path : Steps (window c n v row Q) program m u j
  ticks : j ≤ fuel n
  result : Result c n v row Q u
  frame : SameOutside footprint m u
  writes : PrefixIn program m j footprint
  placed : ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
    At P s.pc (fragment ctl (lowered program) s.pc) →
    ∃ z : State, z.mem = u ∧ z.pc = s.pc+42 ∧ z.halted = false ∧
      run P j s = PMF.pure z ∧ Span (window c n v row Q) z.pc P s z j ∧
      WritePrefix P s j footprint ∧ Preserved P s j ∧ AccessBelow P s j 257 ∧
      z.time ≤ s.time + timeBound n (width c v row Q) (addressBits s.pc)

/-- No rank, capacity, or external window bound is required to obtain this call. -/
theorem correct (i : Input c n v row Q m) : ∃ u j, Call c n v row Q m u j := by
  have room : Room (window c n v row Q) n (countBits (width c v row Q)) :=
    ⟨by change 256 < 257; decide, le_rfl⟩
  obtain ⟨z, k, path, ticks, res, fr, pre, placed⟩ := certify room (fits_width ..) i
  refine ⟨z, k, i, path, ticks, res, fr, pre, ?_⟩
  intro P s hm live atCode
  obtain ⟨y, mem, pc, running, pure, span, _, wp, seen, _, time⟩ := placed P s hm live atCode
  rw [size] at pc
  rw [show addressBits 257 = 9 by decide] at time
  exact ⟨y, mem, pc, running, pure, span, wp, prefix_preserved wp, seen, time⟩

theorem Call.runs (h : Call c n v row Q m u j) :
    Runs (window c n v row Q) program m (fuel n) footprint
      (fun z => z = u ∧ Result c n v row Q z) :=
  ⟨u, j, h.path, h.ticks, ⟨rfl, h.result⟩, h.frame, h.writes⟩

/-- Repeated cardinalities require no reinitialization. This is also the
frame needed by callers that replace the two counts at the next entry. -/
theorem Call.next_input (h : Call c n v row Q m u j) :
    Input c n v row (remaining Q (charge c n v row)) u :=
  ⟨(h.frame _ (by rw [mem_footprint]; omega)).trans h.input.rank,
   (h.frame _ (by rw [mem_footprint]; omega)).trans h.input.divisor,
   (h.frame _ (by rw [mem_footprint]; omega)).trans h.input.depth, h.result.credit,
   (h.frame _ (by rw [mem_footprint]; omega)).trans h.input.mid,
   (h.frame _ (by rw [mem_footprint]; omega)).trans h.input.diff⟩

theorem program_placed (i : Input c n v row Q s.mem) (live : s.halted = false)
    (atCode : At P s.pc (fragment ctl (lowered program) s.pc)) :
    ∃ (j : ℕ) (z : State), Call c n v row Q s.mem z.mem j ∧
      z.pc = s.pc+42 ∧ z.halted = false ∧ run P j s = PMF.pure z ∧
      Span (window c n v row Q) z.pc P s z j ∧ WritePrefix P s j footprint ∧
      Preserved P s j ∧ AccessBelow P s j 257 ∧
      z.time ≤ s.time + timeBound n (width c v row Q) (addressBits s.pc) := by
  obtain ⟨u, k, h⟩ := correct i
  obtain ⟨z, mem, rest⟩ := h.placed P s rfl live atCode
  exact ⟨k, z, mem.symm ▸ h, rest⟩

#print axioms certify
#print axioms prefix_preserved
#print axioms correct
#print axioms program_placed

end CVPRelease.Debit
