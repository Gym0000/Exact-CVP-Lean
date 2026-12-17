import ExactCVP.ReleasePickRowBatch

/-! Composition with the actual 74-instruction bounded draw. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n k p last : ℕ} {W : Window} {a : Bases} {m u : Memory} {x : Batch n k p last}

def budget (n k p N T : ℕ) :=
  PickTicket.budget N T (p+2) + (splitTicks T + copyTicks (n-k))

theorem budget_eq (n k p N T : ℕ) :
    budget n k p N T = 57 + 14 * Nat.clog 2 T + (p+2) * (9 * Nat.clog 2 T + 16) +
        13 * Nat.log 2 N + 8*(n-k) := by
  rw [budget, PickTicket.budget_eq, splitTicks, copyTicks]
  omega

theorem ticks_le (x : Batch n k p last) :
    x.ticks ≤ budget n k p x.xs.length (Suffix.total x.tab) := by
  rw [x.ticks_eq]
  exact Nat.add_le_add_right (PickTicket.ticks_le ..) _

/-- The prefix preserves all the source views and returns both the row and
the separate status. The old contents of the destination do not occur here. -/
structure Result (x : Batch n k p last) (a : Bases) (m : Memory) : Prop extends Resident x a m where
  index : m 215 = (x.index.val : ℤ)
  flag : m 216 = (x.failure.toNat : ℤ)
  saved : m 204 = (Suffix.total x.tab : ℤ)
  cursor : m 253 = ((a.src + x.first : ℕ) : ℤ)
  suffix : WordsAt m (a.vec+k) (vw x.selected)

theorem Result.ticket (out : Result x a m) :
    PickTicket.Result a.sums a.src (Suffix.lookup x.tab) x.fallback x.front m :=
  ⟨out.toResident.entry, out.index, out.flag⟩

theorem Result.status (out : Result x a m) :
    (decide (m 216 = 1), (m 215).toNat) =
      IntegerTable.drawStatus x.tab x.fallback Fin.val x.front :=
  out.ticket.suffix.2.2

theorem Result.exhausted (out : Result x a m) (bad : m 216 = 1) :
    m 215 = 0 ∧ WordsAt m (a.vec+k) (vw (x.xs.get x.fallback)) := by
  have fail : x.failure = true := by
    rw [out.flag] at bad
    cases h : x.failure <;> simp [h] at bad ⊢
  have eq := x.fallback_of_failure fail
  exact ⟨(out.ticket.on_exhaustion bad).1, by simpa only [Batch.selected, eq] using out.suffix⟩

/-- The only loads are the ticket trace followed by the selected record,
in descending column order. This holds even for a successful row zero. -/
theorem prefix_path (b : Layout W a n k x.xs.length (x.first+last)) (g : Bounds W x)
    (h : Resident x a m) :
    ∃ z, Ticket.Path W (writes a.vec n k) pickAndCopy m z x.ticks (x.reads a) ∧ Result x a z := by
  have pb := b.pick g
  obtain ⟨v, f, picked, saved⟩ := pick_total g.positive pb h.entry
  obtain ⟨u, s, addr⟩ := split_path g.positive pb picked.count picked.start saved
  have select : u 215 = (x.index.val : ℤ) := (s.frame 215 (by simp)).trans picked.answer
  have flag : u 216 = (x.failure.toNat : ℤ) := (s.frame 216 (by simp)).trans picked.status
  have hu := h.frame b ((f.frame.mono pick_sub).trans (s.frame.mono split_sub))
  obtain ⟨z, c, words⟩ := copy_path b.toCopyLayout hu.toPointers x.index select
    (CenterRAM.coord_fields.mp (hu.records x.index)) g.small
  have high := b.vecHigh
  have protect (l : ℕ) (lo : 26 ≤ l) (hi : l < 256) : z l = u l := by
    apply c.frame
    rw [mem_copy]
    omega
  have result : Result x a z :=
    ⟨hu.frame b (c.frame.mono copy_sub), (protect 215 (by decide) (by decide)).trans select,
      (protect 216 (by decide) (by decide)).trans flag, (protect 204 (by decide) (by decide)).trans
        ((s.frame 204 (by simp)).trans saved), (protect 253 (by decide) (by decide)).trans addr, words⟩
  rw [x.ticks_eq, x.reads_eq]
  exact ⟨z, (Lookup.widenPath f pick_sub).seq
    ((Lookup.widenPath s split_sub).seq (Lookup.widenPath c copy_sub)), result⟩

theorem prefix_runs (b : Layout W a n k x.xs.length (x.first+last)) (g : Bounds W x)
    (h : Resident x a m) :
    Runs W pickAndCopy m (budget n k p x.xs.length (Suffix.total x.tab)) (writes a.vec n k)
      (Result x a) := by
  obtain ⟨_,path,out⟩ := prefix_path b g h
  exact path.runs (ticks_le x) out

/-- The PickTicket input registers and all reverse registers except the tape
cursor are preserved at every intermediate machine state. -/
theorem descriptors (hv : 256 < a.vec) (f : SameOutside (writes a.vec n k) m u)
    (l : ℕ) (range : 210 ≤ l ∧ l ≤ 214 ∨ l = 217 ∨ 248 ≤ l ∧ l ≤ 255 ∧ l ≠ 253) :
    u l = m l := by
  apply f
  rw [mem_writes, PickTicket.mem_writes]
  omega

end CVPRelease.PickRow
