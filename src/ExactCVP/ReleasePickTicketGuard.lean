import ExactCVP.ReleasePickTicketPrepare

/-! # The packer, strict ticket test and rejection back edge -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

variable {n base src r T t : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n}

/-- The packer and test leave the descriptor, counter and fallback result unchanged. -/
theorem Cursor.frame (c : Cursor m src r T i₀) (fr : SameOutside Draw.writes m u) :
    Cursor u src r T i₀ :=
  ⟨(fr 200 (by decide)).trans c.start, (fr 201 (by decide)).trans c.width,
   (fr 203 (by decide)).trans c.count, (fr 204 (by decide)).trans c.total,
   (fr 215 (by decide)).trans c.row, (fr 216 (by decide)).trans c.flag⟩

theorem Cursor.back (c : Cursor m src r T i₀) : Cursor (m.update ctl 1) src r T i₀ :=
  c.frame ((SameOutside.refl Draw.writes m).update Draw.ctrl_mem 1)

/-- Values needed by either continuation at the comparison jump. -/
structure Compared (w : Window) (m : Memory) (src r T t : ℕ) (i₀ : Fin n) : Prop
    extends Cursor m src r T i₀ where
  value : m 20 = (t : ℤ)
  next : m 21 = ((src + Nat.clog 2 T : ℕ) : ℤ)
  zero : m 22 = 0
  one : m 23 = 1
  diff : m 24 = (T : ℤ) - (t : ℤ)
  paid : bits (m 24) ≤ (w.env 0).width

theorem Compared.valid (c : Compared w m src r T t i₀) : 0 < m 24 ↔ t < T := by
  rw [c.diff]
  omega

private theorem compare_path (b : Bounds w base n src r T) (cur : Cursor m src r T i₀)
    (value : m 20 = (t : ℤ)) (small : t.size ≤ w.width)
    (next : m 21 = ((src + Nat.clog 2 T : ℕ) : ℤ)) (zero : m 22 = 0) (one : m 23 = 1) :
    ∃ u, Ticket.Path w Draw.writes (block compareWord) m u 1 [] ∧ Compared w u src r T t i₀ := by
  have room := b.room
  have wt : addressBits t ≤ (w.env 0).width := data_nat small
  have wT : addressBits T ≤ (w.env 0).width := data_nat b.totalBits
  have safe : safeBlock w compareWord m := by
    simp [compareWord, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, cur.total, value]
    omega
  have written : writesIn Draw.writes compareWord m := by
    simp [compareWord, writesIn, Named.Op.lower, Op.writeAddress, Draw.writes]
  have diff : bits ((T : ℤ) - (t : ℤ)) ≤ (w.env 0).width := by
    apply data_word
    have := Nat.size_le.mp small
    have := Nat.size_le.mp b.totalBits
    apply Nat.size_le.mpr
    omega
  have f := Ticket.Path.block compareWord safe written
  refine ⟨_, f, cur.frame f.frame, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [compareWord, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    cur.total, value, next, zero, one, diff]

/-- Every attempt costs the exact packing clock and one subtraction before branching. -/
theorem read_path (pos : 0 < T) (b : Bounds w base n src (r+1) T)
    (cur : Cursor m src (r+1) T i₀) {y : Fin (Nat.clog 2 T) → Bool}
    (tags : Pilot.B.Tagged m src (List.ofFn y)) :
    ∃ u, Ticket.Path w writes (.seq Draw.packText (block compareWord)) m u
        (Draw.ticks (Nat.clog 2 T) + 1) (tagReads src (List.ofFn y)) ∧
      Compared w u src (r+1) T (Weights.Pure.word y) i₀ := by
  have room := b.tapeEnd
  rw [Nat.succ_mul] at room
  have wb := (clog_le_size pos).trans b.totalBits
  have packBounds : Draw.Bounds w src (List.ofFn y).length := by
    rw [List.length_ofFn]
    refine ⟨b.room, by omega, ?_, wb.trans (by simp only [Window.env]; omega)⟩
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    rw [mem_rg] at ha'
    have away := b.tapeAway (a-src) (by rw [Nat.succ_mul]; omega)
    rw [Nat.add_sub_of_le ha'.1] at away
    exact away (draw_sub ha)
  obtain ⟨v, f, out⟩ := pack_path packBounds (Draw.InputAt.ofFn cur.start cur.width tags)
  rw [List.length_ofFn] at f
  have value := out.value
  rw [pack_word] at value
  have small : (Weights.Pure.word y).size ≤ w.width := by
    rw [Weights.Pure.word_eq]
    exact (Nat.size_le.mpr (Weights.word_lt y)).trans wb
  obtain ⟨u, g, c⟩ := compare_path b (cur.frame f.frame) value small
    (by simpa only [List.length_ofFn] using out.cursor) out.empty out.one
  have path := Lookup.widenPath (f.seq g) draw_sub
  rw [List.append_nil] at path
  exact ⟨u, path, c⟩

/-- Equality with the total rejects. The fall-through transfer is included in the clock. -/
theorem reject_path (b : Bounds w base n src (r+1) T)
    (c : Compared w m src (r+1) T t i₀) (reject : ¬t < T) :
    ∃ u, Ticket.Path w writes branch m u 5 [] ∧ Cursor u (src + Nat.clog 2 T) r T i₀ := by
  have room := b.room
  have bound := b.tapeEnd
  rw [Nat.succ_mul] at bound
  have ptr := address_word (w := w) (i := src + Nat.clog 2 T) (by omega)
  have rem : bits ((r : ℤ) + 1) ≤ (w.env 0).width := by
    simpa using (show bits ((r+1 : ℕ) : ℤ) ≤ (w.env 0).width from data_nat b.countBits)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  rw [Nat.cast_add] at ptr
  have safe : safeBlock w advance m := by
    simp [advance, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, c.next, c.count, c.zero, c.one,
      rem, ptr, one, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes advance m := by
    simp [advance, writesIn, Named.Op.lower, Op.writeAddress]
  have off : ¬0 < m 24 := mt c.valid.mp reject
  refine ⟨_, Ticket.Path.negative (r := r[24]) off room ctrl_mem c.paid
    (Ticket.Path.block advance safe wr), Cursor.back ?_⟩
  constructor <;> simp [advance, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    c.next, c.count, c.zero, c.one, c.width, c.total, c.row, c.flag]

#print axioms read_path
#print axioms reject_path

end CVPRelease.PickTicket
