import ExactCVP.ReleaseOrientForkFold

/-! # Charged return transfer and exact optional-result cases -/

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

open ScoreFold (Reply value advance flag)
variable {r : Request m n} {b H L pc : ℕ} {p : Packet n} {P : Program} {body : Text}
  {s y z : State}

theorem Folded.control {v u : Memory} (h : Folded r p v) (fr : SameOutside {256} v u) :
    Folded r p u := by
  have lowFrame : SameOutside low v u := fr.mono (by simp [mem_low])
  have readSame : ScoreFold.readWinner n u = ScoreFold.readWinner n v := by
    have row : rowView u (v 217).toNat n = rowView v (v 217).toNat n := by
      obtain ⟨_, _, ptr, _, hi, _, _, _, _⟩ := h.result.pointer
      rw [ptr, Int.toNat_natCast]
      exact funext fun i => fr _ (by simp; omega)
    rw [ScoreFold.readWinner, ScoreFold.readWinner, fr 216 (by decide), fr 217 (by decide), row]
  exact ⟨h.raw.keep (keep_low lowFrame _), h.result.keep fr, (fr 217 (by decide)).trans h.ptr,
    (fr 225 (by decide)).trans h.tail, (fr 216 (by decide)).trans h.tag,
    readSame.trans h.optional⟩

/-- H bounds the free pointer over all dense outcomes. b bounds the
present coefficients after allowing the original input encoding. -/
def Request.foldCost (r : Request m n) (b H L : ℕ) :=
  (1 + 3*(max (H+n) L).size +
    (11*(Spec.cvpBits r.B r.t).length + 4*b + (max (H+n) L).size + 6)^2) *
    (34*((m+1)*(n+1)) + 38)

theorem fold_charge (r : Request m n) (b L : ℕ) (le : p.top ≤ H) :
    (r.foldWindow b p.top).unit L * (p.ticks m+2) ≤ r.foldCost b H L := by
  have size := Nat.size_le_size (max_le_max (Nat.add_le_add_right le n) (le_refl L))
  have word := ScoreRAM.wire_word_bound r.B r.t b (p.top+n) L
  rw [Request.foldWindow, ScoreRAM.window_price]
  unfold Request.foldCost ScoreRAM.tickPrice Request.foldWidth
  exact Nat.mul_le_mul (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)) (p.rate m)

/-- Exact local path through the scorer and compiler transfer. The
executable has one common return site for every outcome. -/
structure Returned (r : Request m n) (body : Text) (pc b L : ℕ) (p : Packet n)
    (P : Program) (s y : State) : Prop where
  paid : Paid (r.foldWindow b p.top) L P s y (p.ticks m+2) low
  next : y.pc = exitPC body pc
  out : Folded r p y.mem
  pre : PrefixIn finish s.mem (p.ticks m) low

theorem return_placed (a : Raw r s.mem) (h : Delivered r b p s.mem)
    (live : s.halted = false) (atFold : s.pc = foldPC body pc)
    (placed : Placed P pc body) (limit : exitPC body pc ≤ L) :
    ∃ y, Returned r body pc b L p P s y := by
  obtain ⟨_, path, out⟩ := finish_exact a h
  have here : At P s.pc (fragment ctl (lowered finish) s.pc) := atFold.symm ▸ placed.fold
  have le : s.pc+(lowered finish).size ≤ L := by
    rw [atFold, finish_size]
    unfold exitPC sparsePC at limit
    omega
  obtain ⟨u, first, pos, folded⟩ := pay (post := Folded r p) path out live here le
  rw [atFold, finish_size] at pos
  have back : At P u.pc [.const ctl 1, .jmpPos ctl (exitPC body pc)] := pos.symm ▸ placed.back
  have bank : ctl < (r.foldWindow b p.top).hi := by
    have := a.layout.high.trans h.space
    change 256 < p.top + n
    omega
  have step := Steps.transferSpan first.live back limit bank
  have tr : Paid (r.foldWindow b p.top) L P u (transfer ctl (exitPC body pc) u) 2 {256} :=
    ⟨step, rfl, Build.Trace.edge first.live back (by decide)⟩
  have last : Paid (r.foldWindow b p.top) L P u (transfer ctl (exitPC body pc) u) 2 low :=
    ⟨step, rfl, writePrefix_mono tr.written (by simp [mem_low])⟩
  exact ⟨_, first.join last, transfer_pc .., folded.control tr.frame, path.writes⟩

theorem Returned.charged (h : Returned r body pc b L p P s y) (le : p.top ≤ H) :
    FlagImage.Local P s y (r.foldCost b H L) := h.paid.charge (fold_charge r b L le)

theorem Returned.at_prefix (h : Returned r body pc b L p P s y) (a : Raw r s.mem)
    {j : ℕ} (hj : j ≤ p.ticks m+2) (hz : z ∈ (run P j s).support) :
    SameOutside low s.mem z.mem ∧ Raw r z.mem ∧ Keep r.F s.mem z.mem ∧
    ∀ i > 256, z.mem i = s.mem i := by
  have fr := h.paid.written.frame j hj z hz
  exact ⟨fr, a.keep (keep_low fr _), keep_low fr _, fun _ _ => fr _ (by rw [mem_low]; omega)⟩

namespace Folded

variable {v : Memory} {x y : ScoreFold.Row n}

/-- The fallback is not entered into the minimization as an extra candidate. -/
theorem both_missing (h : Folded r p v) (a : p.first = none) (c : p.second = none) :
    v 216 = 0 ∧ v 217 = (p.top : ℤ) ∧ read n v = 0 ∧ ScoreFold.readWinner n v = none := by
  have tag := h.tag
  have ptr := h.ptr
  have eq := h.result.read_eq
  rw [Packet.selected, a, c] at tag
  rw [Packet.pointer, Packet.selected, a, c] at ptr
  rw [Packet.values, a, c] at eq
  exact ⟨tag, ptr, eq, by rw [ScoreFold.readWinner, tag]; rfl⟩

theorem only_first (h : Folded r p v) (a : p.first = some x) (c : p.second = none) :
    v 216 = 1 ∧ v 217 = (x.1 : ℤ) ∧ read n v = x.2 := by
  have tag := h.tag
  have ptr := h.ptr
  have eq := h.result.read_eq
  rw [Packet.selected, a, c] at tag
  rw [Packet.pointer, Packet.selected, a, c] at ptr
  rw [Packet.values, a, c] at eq
  exact ⟨tag, ptr, eq⟩

theorem only_second (h : Folded r p v) (a : p.first = none) (c : p.second = some y) :
    v 216 = 1 ∧ v 217 = (y.1 : ℤ) ∧ read n v = y.2 := by
  have tag := h.tag
  have ptr := h.ptr
  have eq := h.result.read_eq
  rw [Packet.selected, a, c] at tag
  rw [Packet.pointer, Packet.selected, a, c] at ptr
  rw [Packet.values, a, c] at eq
  exact ⟨tag, ptr, eq⟩

theorem both_present (h : Folded r p v) (a : p.first = some x) (c : p.second = some y) :
    v 216 = 1 ∧
    if CVPBase.Distance.squared r.B r.t y.2 < CVPBase.Distance.squared r.B r.t x.2 then
      v 217 = (y.1 : ℤ) ∧ read n v = y.2
    else v 217 = (x.1 : ℤ) ∧ read n v = x.2 := by
  have tag := h.tag
  have ptr := h.ptr
  have eq := h.result.read_eq
  simp only [Packet.pointer, Packet.selected, a, c, advance, Tiny.score_eq] at tag ptr
  simp only [Packet.values, Request.combine, a, c, value, Option.map_some,
    Orient.combine_some] at eq
  split_ifs at tag ptr eq ⊢ <;> exact ⟨tag, ptr, eq⟩

end Folded

#print axioms fold_charge
#print axioms return_placed
#print axioms Returned.at_prefix
#print axioms Folded.both_missing
#print axioms Folded.only_first
#print axioms Folded.only_second
#print axioms Folded.both_present

end CVPRelease.OrientFork

