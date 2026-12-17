import ExactCVP.ReleaseListHeadersWarm

/-!
# Exact move prefixes at the two controller depths

The direct instance uses the short count at 127. The count of either
shifted instance is at 105. For the latter, the original table can be
recovered across both setup and an arbitrary intervening allocation.
-/
namespace CVPRelease.ListHeaders

open LinftySVP.Algorithm (Memory State Program)
open CVP.Parameters (Schedule)
open Spec (Basis Coeff)
open TapeRAM (Tape)
open HotSetup (Ready finish Rows)
open CanonRows (nextFree)
open Edge (TableAt)
open GridArgs (hotRows coldRows Samples)

variable {m n p f b : ℕ} {B : Basis m n} {t₀ t : Fin m → ℚ} {w : Tape n}
  {x z y u : State} {s : Memory} {side : Side} {c : Call} {P : Program}
  {us : List (Coeff n)} {v : Variant} {a : Args} {d : View} {sch : Schedule}

def selectedRows (v : Variant) (s : Memory) (n : ℕ) : List (Coeff n) :=
  match v with
  | .direct => coldRows n s
  | .left | .right => hotRows n s

theorem Delivered.selected (h : Delivered v m n a d B t₀ t P u y)
    (ports : Ports v m n a u.mem) : prefixRows y.mem n = selectedRows v u.mem n := by
  rw [h.moves]
  have count := ports.count
  cases v <;> simp only [selectedRows, coldRows, hotRows, slots] at count ⊢ <;>
    rw [ports.moves, count, Int.toNat_natCast, Int.toNat_natCast]

/-- Optional identification with the schedule uses the existing sampling
law. This law is never required for the physical instruction trace. -/
theorem Delivered.scheduled (h : Delivered v m n a d B t₀ t P u y)
    (ports : Ports v m n a u.mem) (samples : Samples B sch us u.mem) :
    let rows := ForestInput.prefixOf B (y.mem 165).toNat 4 us
    prefixRows y.mem n = rows ∧ y.mem 184 = (rows.length : ℤ) ∧
      CorrBatch.Rows y.mem (y.mem 183).toNat rows := by
  intro rows
  have split := h.header.split.trans ports.split.symm
  have eq : prefixRows y.mem n = rows := by
    unfold rows
    rw [split, h.selected ports]
    cases v
    · exact samples.coldPrefix.symm
    · exact samples.whole.trans samples.hotPrefix.symm
    · exact samples.whole.trans samples.hotPrefix.symm
  rw [← eq]
  exact ⟨rfl, h.published.moveCount, h.published.moveData⟩

theorem rows_base (rows : Rows p f m us s) : p ≤ f := by
  have := rows.room
  rw [CanonRows.next_eq] at this
  omega

theorem Retained.table {o : ℕ} (old : Retained f s u.mem) (lo : 265 ≤ o)
    (top : o + us.length*n ≤ f) (rows : TableAt s o us.get) : TableAt u.mem o us.get := by
  intro i j
  have := Edge.flat_bound i j
  exact (old _ (by omega) (by omega)).trans (rows i j)

/-- The row payload and both movement descriptors come from the real
hot-setup entry. The intervening state need not preserve the other trial. -/
theorem retained_rows (r : Ready true x p f b B t w z) (rows : Rows p f m us x.mem)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors side z.mem u.mem)
    (count : u.mem 105 = z.mem 105) : Rows p (finish f m n) m us u.mem := by
  have saved := rows.keep r.toReturned
  have lo : 265 ≤ nextFree p m n := r.again.high.trans (by rw [CanonRows.next_eq]; omega)
  exact ⟨saved.high, saved.room, desc.moves.trans saved.base, count.trans saved.count,
    old.table lo saved.room saved.data⟩

/-- Both the real movement length and the returned number of columns
are allowed to be zero. No length is inferred by division by the stride. -/
theorem warm_rows (r : Ready true x p f b B t w z) (rows : Rows p f m us x.mem)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors side z.mem u.mem)
    (count : u.mem 105 = z.mem 105) (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, WarmExit side p f b c B t w P u y ∧
      c.K = us.length ∧ prefixRows y.mem n = us ∧ y.mem 184 = (us.length : ℤ) ∧
      CorrBatch.Rows y.mem (y.mem 183).toNat us ∧ (y.mem 183).toNat + us.length*n ≤ c.F := by
  have table := retained_rows r rows old desc count
  obtain ⟨y, out⟩ := warm r (rows_base rows) old desc call live site
  have eq := out.hot.trans table.hot
  exact ⟨y, out, Int.natCast_inj.mp (call.count.symm.trans table.count), eq,
    eq ▸ out.published.moveCount, eq ▸ out.published.moveData,
    by rw [out.header.moves, Int.toNat_natCast]; exact table.room.trans out.room⟩

/-- The source may keep just the three counters 105, 120 and 123 in
addition to the six descriptors. The raw grid and margin can be replaced. -/
structure Controls (s u : Memory) : Prop where
  count : u 105 = s 105
  split : u 120 = s 120
  exponent : u 123 = s 123

theorem warm_scheduled (r : Ready true x p f b B t w z) (rows : Rows p f m us x.mem)
    (samples : Samples B sch us x.mem) (counters : GridArgs.Counters sch n (GridArgs.height B) x.mem)
    (old : Retained (finish f m n) z.mem u.mem) (desc : Descriptors side z.mem u.mem)
    (keep : Controls z.mem u.mem) (call : Scalars c u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, WarmExit side p f b c B t w P u y ∧
      y.mem 165 = (CVP.Parameters.hot sch n : ℤ) ∧ y.mem 166 = (CVP.Parameters.table n : ℤ) ∧
      prefixRows y.mem n = ForestInput.prefixOf B (CVP.Parameters.hot sch n) 4 us ∧
      y.mem 184 = (us.length : ℤ) ∧ CorrBatch.Rows y.mem (y.mem 183).toNat us := by
  obtain ⟨y, out, _, eq, length, table, _⟩ := warm_rows r rows old desc keep.count call live site
  have bank := r.toReturned.counters counters
  have full := (samples.both counters).1
  exact ⟨y, out, out.header.split.trans (call.split.symm.trans (keep.split.trans bank.upper)),
    out.header.exponent.trans (call.exponent.symm.trans (keep.exponent.trans bank.hotTable)),
    eq.trans (samples.whole.symm.trans full), length, table⟩

#print axioms Delivered.selected
#print axioms Delivered.scheduled
#print axioms retained_rows
#print axioms warm_rows
#print axioms warm_scheduled
end CVPRelease.ListHeaders
