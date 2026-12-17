import ExactCVP.ReleaseResidueRAMPrepare

/-! The single load pass and the strict whole-word test. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {T t : ℕ}

private theorem compare_path (room : 256 < w.hi) (wt : t.size ≤ w.width)
    (wT : T.size ≤ w.width) (value : m 20 = (t : ℤ)) (total : m 202 = (T : ℤ)) :
    ∃ u, Ticket.Path w {24} (block compareWord) m u 1 [] ∧
      u 24 = (T : ℤ) - (t : ℤ) ∧ LinftySVP.Algorithm.bits (u 24) ≤ (w.env 0).width := by
  have wa : LinftySVP.Algorithm.addressBits t ≤ (w.env 0).width := PickTicket.data_nat wt
  have wb : LinftySVP.Algorithm.addressBits T ≤ (w.env 0).width := PickTicket.data_nat wT
  have safe : safeBlock w compareWord m := by
    simp [compareWord, safeBlock, safeOp, Named.Op.lower, instruction,
      memoryAddresses, operands, value, total]
    omega
  have wr : writesIn {24} compareWord m := by
    simp [compareWord, writesIn, Named.Op.lower, writeAddress]
  have diff : LinftySVP.Algorithm.bits ((T : ℤ) - (t : ℤ)) ≤ (w.env 0).width := by
    apply data_word
    have := Nat.size_le.mp wt
    have := Nat.size_le.mp wT
    apply Nat.size_le.mpr
    omega
  refine ⟨_, Ticket.Path.block compareWord safe wr, ?_⟩
  simp [compareWord, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, total, value, diff]

theorem choose_path (room : 256 < w.hi) (wt : t.size ≤ w.width)
    (value : m 20 = (t : ℤ)) (zero : m 22 = 0) (diff : m 24 = (T : ℤ) - (t : ℤ))
    (paid : LinftySVP.Algorithm.bits (m 24) ≤ (w.env 0).width) :
    ∃ u, Ticket.Path w {203, 256} choose m u (branchTicks T t) [] ∧
      u 203 = (selectWord T t : ℤ) := by
  by_cases yes : t < T
  · rw [selectWord, branchTicks, ite_eq_left yes, ite_eq_left yes]
    have wa : LinftySVP.Algorithm.addressBits t ≤ (w.env 0).width := PickTicket.data_nat wt
    have safe : safeBlock w keep m := by
      simp [keep, safeBlock, safeOp, Named.Op.lower, instruction,
        memoryAddresses, operands, value, zero, show LinftySVP.Algorithm.bits (0 : ℤ) = 0 from rfl]
      omega
    have wr : writesIn {203, 256} keep m := by
      simp [keep, writesIn, Named.Op.lower, writeAddress]
    have on : 0 < m 24 := by rw [diff]; omega
    refine ⟨_, Ticket.Path.positive (r := r[24]) on room paid (Ticket.Path.block keep safe wr), ?_⟩
    simp [keep, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, value, zero]
  · rw [selectWord, branchTicks, ite_eq_right yes, ite_eq_right yes]
    have safe : safeBlock w reject m := by
      simp [reject, safeBlock, safeOp, Named.Op.lower, instruction,
        memoryAddresses, operands, show LinftySVP.Algorithm.bits (0 : ℤ) = 0 from rfl]
      omega
    have wr : writesIn {203, 256} reject m := by
      simp [reject, writesIn, Named.Op.lower, writeAddress]
    have off : ¬0 < m 24 := by rw [diff]; omega
    refine ⟨_, Ticket.Path.negative (r := r[24]) off room (by decide) paid
      (Ticket.Path.block reject safe wr), ?_⟩
    simp [reject, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, show ctl = 256 from rfl]

/-- At the boundary, both the original and the selected word can be inspected. -/
structure Selected (m : LinftySVP.Algorithm.Memory) (p src : ℕ) (x : Tape n H) : Prop
    extends Descriptor m n p src where
  word : m 20 = (raw p x : ℤ)
  cursor : m 21 = ((src + width n p : ℕ) : ℤ)
  zero : m 22 = 0
  one : m 23 = 1
  difference : m 24 = ((p^n : ℕ) : ℤ) - (raw p x : ℤ)
  chosen : m 203 = (accepted p x : ℤ)

/-- The exact trace stops at the first unused address for either outcome. -/
theorem attempt_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) (d : Descriptor m n p src) :
    ∃ u, Ticket.Path w scratch attempt m u
        (9*width n p+8+branchTicks (p^n) (raw p x)) (reads src p x) ∧ Selected u p src x := by
  obtain ⟨v, f, out⟩ := PickTicket.pack_path (b.pack small x)
    (Draw.InputAt.ofFn d.start d.len (sample_tagged small e.tags))
  rw [List.length_ofFn] at f
  have word : v 20 = (raw p x : ℤ) := by rw [out.value, PickTicket.pack_word]; rfl
  have cursor := out.cursor
  rw [List.length_ofFn] at cursor
  have total := (d.frame f.frame).total
  have wt := (raw_size p x).trans (b.width_fit small)
  obtain ⟨y, g, sub, paid⟩ := compare_path b.room wt (b.power hp small le_rfl) word total
  obtain ⟨u, k, chosen⟩ := choose_path b.room wt ((g.frame 20 (by decide)).trans word)
    ((g.frame 22 (by decide)).trans out.empty) sub paid
  have gsub : ({24} : Finset ℕ) ⊆ scratch := by decide
  have ksub : ({203, 256} : Finset ℕ) ⊆ scratch := by decide
  have path := (Lookup.widenPath f draw_sub).seq
    ((Lookup.widenPath g gsub).seq (Lookup.widenPath k ksub))
  rw [List.append_nil, List.append_nil, Draw.ticks, show 9*width n p+7+(1+branchTicks (p^n) (raw p x)) =
    9*width n p+8+branchTicks (p^n) (raw p x) by omega] at path
  have fr : SameOutside ({24, 203, 256} : Finset ℕ) v u :=
    (g.frame.mono (by decide)).trans (k.frame.mono (by decide))
  have dv := d.frame f.frame
  exact ⟨u, path, ⟨(fr 200 (by decide)).trans dv.start, (fr 201 (by decide)).trans dv.len,
    (fr 202 (by decide)).trans total⟩, (fr 20 (by decide)).trans word,
    (fr 21 (by decide)).trans cursor, (fr 22 (by decide)).trans out.empty,
    (fr 23 (by decide)).trans out.one, (k.frame 24 (by decide)).trans sub, chosen⟩

#print axioms choose_path
#print axioms attempt_path

end CVPRelease.ResidueRAM
