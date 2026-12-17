import ExactCVP.ReleasePickTicketGuard

/-! # One binary search on the accepting branch -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

variable {n base src r T t : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n}

theorem Bounds.search (b : Bounds w base n src r (Weights.Pure.total A))
    (ht : t < Weights.Pure.total A) : Ticket.Bounds w base (Weights.cumulative A) t := by
  refine ⟨b.room, ?_,
    b.arrayEnd, (Nat.size_le_size ht.le).trans b.totalBits, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro a ha h
    rw [mem_rg] at h
    have away := b.arrayAway (a-base) (by omega)
    rw [Nat.add_sub_of_le h.1] at away
    exact away (ticket_sub ha)
  intro i
  have le := (Weights.cumulative_le_total A i).trans_eq (Weights.Pure.total_eq A).symm
  exact (Nat.size_le_size le).trans b.totalBits

private theorem handoff_path (tab : Table m base A)
    (b : Ticket.Bounds w base (Weights.cumulative A) t) (away : ∀ i < n, base+i ∉ writes)
    (value : m 20 = (t : ℤ)) :
    ∃ u, Ticket.Path w writes (block handoff) m u 5 [] ∧
      Ticket.Entry u base (Weights.cumulative A) t ∧ u 203 = 0 ∧ u 216 = 0 := by
  have room := b.room
  have fit := b.fits
  have ptr : addressBits base ≤ (w.env 0).width := address_word (by omega)
  have len : addressBits n ≤ (w.env 0).width := address_word (by omega)
  have wt : addressBits t ≤ (w.env 0).width := data_word b.ticket
  have safe : safeBlock w handoff m := by
    simp [handoff, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, value, tab.ptr, tab.len,
      show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes handoff m := by
    simp [handoff, writesIn, Named.Op.lower, Op.writeAddress]
  have f := Ticket.Path.block handoff safe wr
  refine ⟨_, f, ⟨?_, ?_, ?_, (tab.frame away f.frame).cells⟩, ?_, ?_⟩
  all_goals simp [handoff, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    tab.ptr, tab.len, value]

/-- Both outcomes have a zero loop counter. The status bit is independent of the row. -/
structure Stopped (m : Memory) (i : Fin n) (exhausted : Bool) : Prop where
  count : m 203 = 0
  row : m 215 = (i.val : ℤ)
  flag : m 216 = (exhausted.toNat : ℤ)

theorem Stopped.back {i : Fin n} {d : Bool} (s : Stopped m i d) :
    Stopped (m.update ctl 1) i d := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, s.count, s.row, s.flag]

private theorem publish_path {i : Fin n} (room : 256 < w.hi) (fit : n ≤ w.hi)
    (value : m 20 = (i.val : ℤ)) (zero : m 203 = 0) (ok : m 216 = 0) :
    ∃ u, Ticket.Path w writes (block publish) m u 1 [] ∧ Stopped u i false := by
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (i.isLt.le.trans fit)
  have safe : safeBlock w publish m := by
    simp [publish, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, zero, value, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes publish m := by
    simp [publish, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block publish safe wr, ?_⟩
  constructor <;> simp [publish, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    value, zero, ok]

/-- The binary cut is the pure scan even when several cumulative entries agree. -/
theorem accept_path (b : Bounds w base n src r (Weights.Pure.total A)) (tab : Table m base A)
    (c : Compared w m src r (Weights.Pure.total A) t i₀) (ht : t < Weights.Pure.total A) :
    ∃ u, Ticket.Path w writes branch m u (7 + Ticket.ticks (Weights.cumulative A) t)
        (Lookup.probes base A t) ∧ Stopped u (Weights.Pure.ticket A ⟨t, ht⟩) false := by
  have sb := b.search ht
  obtain ⟨v, f, e, zero, ok⟩ := handoff_path tab sb b.arrayAway c.value
  obtain ⟨y, g, found⟩ := Ticket.search_path sb (Lookup.sorted A) e
  have hit := found.lower
  rw [Lookup.index_pure A ht] at hit
  obtain ⟨u, h, out⟩ := publish_path b.room ((Nat.le_add_left n base).trans b.arrayEnd)
    hit ((g.frame 203 (by simp)).trans zero) ((g.frame 216 (by simp)).trans ok)
  have hpath := f.seq ((Lookup.widenPath g ticket_sub).seq h)
  rw [List.append_nil, List.nil_append] at hpath
  rw [show 7 + Ticket.ticks (Weights.cumulative A) t =
    1 + (5 + (Ticket.ticks (Weights.cumulative A) t + 1)) by omega]
  exact ⟨u, Ticket.Path.positive (r := r[24]) (c.valid.mpr ht) b.room c.paid hpath, out⟩

#print axioms accept_path

end CVPRelease.PickTicket
