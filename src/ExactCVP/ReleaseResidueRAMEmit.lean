import ExactCVP.ReleaseResidueRAMDigit

/-! The output loop advances through a shrinking interval and ends at its exclusive limit. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {q ptr : ℕ}

theorem digit_ctrl : ctl ∈ digitWrites ptr j := mem_digitWrites.mpr (.inl rfl)

theorem head_sub : digitWrites ptr 1 ⊆ digitWrites ptr (j+1) := by
  intro a ha
  rw [mem_digitWrites] at ha ⊢
  omega

theorem tail_sub : digitWrites (ptr+1) j ⊆ digitWrites ptr (j+1) := by
  intro a ha
  rw [mem_digitWrites] at ha ⊢
  omega

/-- At each test the remaining quotient is divided again, regardless of whether
it is already zero. The tail path cannot write the digit just emitted. -/
theorem digit_loop_path (hp : 0 < p) (small : p < 2 ^ (H+17)) (b : Bounds w n H src dst)
    (start : dst ≤ ptr) (endOK : ptr+j ≤ dst+n) (fit : q.size ≤ w.width)
    (c : Cursor m p ptr j q) :
    ∃ u, Ticket.Path w (digitWrites ptr j) digitLoop m u (8*j+3) [] ∧
      Cursor u p (ptr+j) 0 (q / p^j) ∧
      ∀ i < j, u (ptr+i) = ((q / p^i % p : ℕ) : ℤ) := by
  induction j generalizing m ptr q with
  | zero =>
    have off : ¬0 < m 22 := by simp [c.left]
    have paid : LinftySVP.Algorithm.bits (m 22) ≤ (w.env 0).width := by
      rw [c.left]
      exact Nat.zero_le _
    exact ⟨_, Ticket.Path.finish (r := r[22]) off b.room digit_ctrl paid,
      by simpa using c.back, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    have on : 0 < m 22 := by rw [c.left]; omega
    have paid : LinftySVP.Algorithm.bits (m 22) ≤ (w.env 0).width := by
      rw [c.left]
      exact b.count (by omega : j+1 ≤ n)
    obtain ⟨v, f, first, next⟩ := put_path hp small b start endOK fit c
    have fit' := (Nat.size_le_size (Nat.div_le_self q p)).trans fit
    obtain ⟨u, g, last, tail⟩ := ih (ptr := ptr+1) (by omega) (by omega) fit' next.back
    rw [show 8*(j+1)+3 = 1+5+2+(8*j+3) by omega]
    refine ⟨u, Ticket.Path.more (r := r[22]) on b.room digit_ctrl paid
      (Lookup.widenPath f head_sub) (Lookup.widenPath g tail_sub), ?_, ?_⟩
    · rw [Nat.div_div_eq_div_mul, ← pow_succ', show ptr+1+j = ptr+(j+1) by omega] at last
      exact last
    · rintro (_ | i) hi
      · have free := (b.free ptr start (by omega)).1
        rw [mem_scratch] at free
        have away : ptr ∉ digitWrites (ptr+1) j := by rw [mem_digitWrites]; omega
        rw [Nat.add_zero, pow_zero, Nat.div_one, g.frame ptr away]
        simpa [Finsupp.update_apply, show ctl = 256 from rfl, show ptr ≠ 256 by omega] using first
      · have val := tail i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show ptr+1+i = ptr+(i+1) by omega] at val
        exact val

/-- A persistent physical record of the size and the accepted whole word,
along with the exact little-endian output and final digit cursor. -/
structure Output (u : LinftySVP.Algorithm.Memory) (p src dst : ℕ) (x : Tape n H) : Prop
    extends Descriptor u n p src where
  chosen : u 203 = (accepted p x : ℤ)
  done : Cursor u p (dst+n) 0 0
  cells : ∀ i : Fin n, u (dst+i.val) = ((Residue.paddedDraw n p H 1 x i).val : ℤ)

theorem emit_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) (s : Selected m p src x) :
    ∃ u, Ticket.Path w (digitWrites dst n) emit m u (8*n+6) [] ∧ Output u p src dst x := by
  have hq := accepted_lt hp x
  have fit := (Nat.size_le_size hq.le).trans (b.power hp small le_rfl)
  obtain ⟨v, f, cur⟩ := digit_init_path b e s fit
  obtain ⟨u, g, last, cells⟩ := digit_loop_path hp small b le_rfl le_rfl fit cur
  rw [Nat.div_eq_of_lt hq] at last
  have path := (Lookup.widenPath f (show Draw.writes ⊆ digitWrites dst n from
    Finset.subset_union_left)).seq g
  have kept (a : ℕ) (lo : 200 ≤ a) (hi : a ≤ 203) : u a = m a := by
    apply path.frame
    rw [mem_digitWrites]
    have avoid := b.free a
    simp only [mem_scratch] at avoid
    omega
  rw [show 8*n+6 = 3+(8*n+3) by omega]
  refine ⟨u, path, ⟨(kept 200 (by decide) (by decide)).trans s.start,
    (kept 201 (by decide) (by decide)).trans s.len, (kept 202 (by decide) (by decide)).trans
      s.total⟩, (kept 203 (by decide) (by decide)).trans s.chosen, last, fun i => ?_⟩
  rw [padded_val]
  exact cells i.val i.isLt

#print axioms digit_loop_path
#print axioms emit_path

end CVPRelease.ResidueRAM
