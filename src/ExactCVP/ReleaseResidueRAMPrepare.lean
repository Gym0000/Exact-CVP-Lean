import ExactCVP.ReleaseResidueRAMPower

/-! Physically compute the requested prefix length from the product. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

theorem Bounds.width_fit (b : Bounds w n H src dst) (small : p < 2 ^ (H+17)) :
    width n p ≤ w.width := (width_le n small).trans (by have := b.wide; omega)

theorem Bounds.pack (b : Bounds w n H src dst) (small : p < 2 ^ (H+17)) (x : Tape n H) :
    Draw.Bounds w src (List.ofFn (sample p x)).length := by
  rw [List.length_ofFn]
  exact Draw.Bounds.of_high b.high ((Nat.add_le_add_left (width_le n small) _).trans b.tapeEnd)
    (b.width_fit small)

private theorem pred_path (hp : 0 < p) (small : p < 2 ^ (H+17)) (b : Bounds w n H src dst)
    (h : Product m p n 0) :
    ∃ u, Ticket.Path w Draw.writes (block predecessor) m u 1 [] ∧
      u 20 = ((p ^ n - 1 : ℕ) : ℤ) := by
  have room := b.room
  have wt : LinftySVP.Algorithm.bits ((p : ℤ)^n) ≤ (w.env 0).width := by
    simpa only [Nat.cast_pow] using
      (show LinftySVP.Algorithm.bits ((p^n : ℕ) : ℤ) ≤ (w.env 0).width from
        PickTicket.data_nat (b.power hp small le_rfl))
  have safe : safeBlock w predecessor m := by
    simp [predecessor, safeBlock, safeOp, Named.Op.lower, instruction,
      memoryAddresses, operands, h.value, h.one, wt, b.one]
    omega
  have wr : writesIn Draw.writes predecessor m := by
    simp [predecessor, writesIn, Named.Op.lower, writeAddress, Draw.writes]
  refine ⟨_, Ticket.Path.block predecessor safe wr, ?_⟩
  simp [predecessor, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.value,
    h.one, Nat.cast_sub (show 1 ≤ p^n from pow_pos hp n)]

/-- All three physical words needed by the reader and signed comparison. -/
structure Descriptor (m : LinftySVP.Algorithm.Memory) (n p src : ℕ) : Prop where
  start : m 200 = (src : ℤ)
  len : m 201 = (width n p : ℤ)
  total : m 202 = ((p^n : ℕ) : ℤ)

theorem Descriptor.frame (d : Descriptor m n p src) (fr : SameOutside Draw.writes m u) :
    Descriptor u n p src :=
  ⟨(fr _ (by decide)).trans d.start, (fr _ (by decide)).trans d.len,
   (fr _ (by decide)).trans d.total⟩

private theorem route_path (small : p < 2 ^ (H+17)) (b : Bounds w n H src dst)
    (base : m 223 = (src : ℤ)) (len : m 21 = (width n p : ℤ))
    (total : m 202 = ((p^n : ℕ) : ℤ)) :
    ∃ u, Ticket.Path w scratch (block route) m u 3 [] ∧ Descriptor u n p src := by
  have room := b.room
  have ws : LinftySVP.Algorithm.addressBits src ≤ (w.env 0).width :=
    address_word (by have := b.tapeEnd; omega)
  have wl : LinftySVP.Algorithm.addressBits (width n p) ≤ (w.env 0).width :=
    PickTicket.data_nat ((Setup.size_self _).trans (b.width_fit small))
  have safe : safeBlock w route m := by
    simp [route, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, base, len, show LinftySVP.Algorithm.bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn scratch route m := by
    simp [route, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block route safe wr, ?_⟩
  constructor <;> simp [route, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    base, len, total]

/-- No indirect load occurs during the two arithmetic loops. -/
theorem prepare_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    ∃ u, Ticket.Path w scratch prepare m u (15+5*n+7*width n p) [] ∧
      Descriptor u n p src := by
  obtain ⟨v, f, prod⟩ := power_path hp small b e
  obtain ⟨y, g, pred⟩ := pred_path hp small b prod
  have wide : (p^n-1).size ≤ (w.env 0).width :=
    PickTicket.data_nat ((Nat.size_le_size (Nat.sub_le ..)).trans (b.power hp small le_rfl))
  obtain ⟨z, k, len⟩ := PickTicket.size_path b.room wide pred
  rw [← width_eq n hp] at k len
  have total := (k.frame 202 (by decide)).trans ((g.frame 202 (by decide)).trans prod.value)
  have base := (k.frame 223 (by decide)).trans ((g.frame 223 (by decide)).trans
    ((f.frame 223 (by simp)).trans e.source))
  obtain ⟨u, last, d⟩ := route_path small b base len total
  rw [show 15+5*n+7*width n p = 5*n+7+(1+(1+(7*width n p+3)+3)) by omega]
  exact ⟨u, f.seq ((Lookup.widenPath g draw_sub).seq ((Lookup.widenPath k size_sub).seq last)), d⟩

#print axioms prepare_path

end CVPRelease.ResidueRAM
