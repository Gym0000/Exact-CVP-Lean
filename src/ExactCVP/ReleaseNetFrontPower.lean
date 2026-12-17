import ExactCVP.ReleaseNetFrontLayout

/-! # Exact doubling loop and dyadic translation -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

private theorem double_path (room : 256 < w.hi) (wide : l + (k+1) + 1 ≤ (w.env 0).width)
    (count : m 20 = ((k+1 : ℕ) : ℤ)) (acc : m 21 = ((2^l : ℕ) : ℤ)) :
    ∃ z, Ticket.Path w Setup.loopWrites (block Setup.doubleOps) m z 3 [] ∧
      z 20 = (k : ℤ) ∧ z 21 = ((2^(l+1) : ℕ) : ℤ) := by
  have one : ramBits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; omega
  have hk : ramBits ((k : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (show ramBits ((k+1 : ℕ) : ℤ) ≤ (w.env 0).width from (Setup.size_self _).trans (by omega))
  have ha : ramBits ((2 : ℤ)^l) ≤ (w.env 0).width := by
    have : (2^l : ℕ).size ≤ (w.env 0).width := by rw [Nat.size_pow]; omega
    simpa using (show ramBits ((2^l : ℕ) : ℤ) ≤ (w.env 0).width from this)
  have safe : safeBlock w Setup.doubleOps m := by
    simp [Setup.doubleOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, count, acc, one, hk, ha]
    omega
  have wr : writesIn Setup.loopWrites Setup.doubleOps m := by
    simp [Setup.doubleOps, writesIn, Named.Op.lower, opWrite, Setup.loopWrites]
  refine ⟨_, Ticket.Path.block Setup.doubleOps safe wr, ?_⟩
  simp [Setup.doubleOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    count, acc, pow_succ, mul_two]

private theorem doublings (room : 256 < w.hi) (wide : l+k+1 ≤ (w.env 0).width)
    (count : m 20 = (k : ℤ)) (acc : m 21 = ((2^l : ℕ) : ℤ)) :
    ∃ z, Ticket.Path w Setup.loopWrites (.whilePos r[20] (block Setup.doubleOps)) m z
      (6*k+3) [] ∧ z 21 = ((2^(l+k) : ℕ) : ℤ) := by
  induction k generalizing l m with
  | zero =>
    have off : ¬0 < m 20 := by simp [count]
    have paid : ramBits (m 20) ≤ (w.env 0).width := by rw [count]; exact Nat.zero_le _
    refine ⟨_, Ticket.Path.finish (r := r[20]) off room (by decide) paid, ?_⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, acc]
  | succ k ih =>
    have on : 0 < m 20 := by rw [count]; omega
    have paid : ramBits (m 20) ≤ (w.env 0).width := by
      rw [count, Setup.bits_nat]
      exact (Setup.size_self _).trans (by omega)
    obtain ⟨y, step, cnt, power⟩ := double_path room wide count acc
    obtain ⟨z, rest, value⟩ := ih (m := y.update ctl 1) (l := l+1) (by omega)
      (by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using cnt)
      (by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using power)
    rw [show 6*(k+1)+3 = 1+3+2+(6*k+3) by omega, show l+(k+1) = l+1+k by omega]
    exact ⟨z, Ticket.Path.more (r := r[20]) on room (by decide) paid step rest, value⟩

/-- The counter and the accumulator are charged for every iteration, including
the zero-exponent exit. The counter can start in an arbitrary dirty bank. -/
theorem power_path (room : 256 < w.hi) (wide : k+1 ≤ (w.env 0).width)
    (count : m 20 = (k : ℤ)) :
    ∃ z, Ticket.Path w Setup.loopWrites Setup.powText m z (1+(6*k+3)) [] ∧
      z 21 = ((2^k : ℕ) : ℤ) := by
  have one : ramBits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; omega
  have init := Lookup.Pass.atom (Build.const_run (w := w) (E := Setup.loopWrites) (m := m)
    r[21] 1 room (by decide) one)
  obtain ⟨z, f, val⟩ := doublings (m := m.update 21 1) (l := 0) (k := k) room
    (by omega) (by simp [Finsupp.update_apply, count]) (by simp)
  exact ⟨z, init.seq f, by simpa using val⟩

private theorem scale_path (room : 256 < w.hi) (wide : k+1 ≤ (w.env 0).width)
    (len : m 201 = (k : ℤ)) :
    ∃ z, Ticket.Path w candidateWrites (.seq (block exponent) Setup.powText) m z
      (2+(1+(6*k+3))) [] ∧ z 21 = ((2^k : ℕ) : ℤ) := by
  have wk : addrBits k ≤ (w.env 0).width := (Setup.size_self _).trans (by omega)
  have safe : safeBlock w exponent m := by
    simp [exponent, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, len, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn candidateWrites exponent m := by
    simp [exponent, writesIn, Named.Op.lower, opWrite]
  have first := Ticket.Path.block exponent safe wr
  have count : evalBlock exponent m 20 = (k : ℤ) := by
    simp [exponent, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, len]
  obtain ⟨z, f, val⟩ := power_path room wide count
  exact ⟨z, first.seq (Lookup.widenPath f counter_sub), val⟩

private theorem save_path (room : 256 < w.hi) (wide : k+1 ≤ (w.env 0).width)
    (power : m 21 = ((2^k : ℕ) : ℤ)) :
    ∃ z, Ticket.Path w candidateWrites (block savePower) m z 2 [] ∧
      z 204 = ((2^k : ℕ) : ℤ) := by
  have ha : ramBits ((2 : ℤ)^k) ≤ (w.env 0).width := by
    have : (2^k : ℕ).size ≤ (w.env 0).width := by rw [Nat.size_pow]; exact wide
    simpa using (show ramBits ((2^k : ℕ) : ℤ) ≤ (w.env 0).width from this)
  have safe : safeBlock w savePower m := by
    simp [savePower, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, power, ha, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn candidateWrites savePower m := by
    simp [savePower, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block savePower safe wr, ?_⟩
  simp [savePower, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, power]

private theorem translate_path (room : 256 < w.hi) (wide : k+1 ≤ (w.env 0).width)
    (d : Fin (Nat.pow 2 k)) (power : m 204 = ((2^k : ℕ) : ℤ))
    (val : m 20 = (d.val : ℤ)) (zero : m 22 = 0) (one : m 23 = 1) :
    ∃ z, Ticket.Path w candidateWrites (block translate) m z 1 [] ∧
      z 20 = (Range.candidate k d : ℤ) ∧ z 22 = 0 ∧ z 23 = 1 := by
  have ha : ramBits ((2 : ℤ)^k) ≤ (w.env 0).width := by
    have : (2^k : ℕ).size ≤ (w.env 0).width := by rw [Nat.size_pow]; exact wide
    simpa using (show ramBits ((2^k : ℕ) : ℤ) ≤ (w.env 0).width from this)
  have hd : addrBits d.val ≤ (w.env 0).width :=
    (Nat.size_le.mpr d.isLt).trans (by omega)
  have safe : safeBlock w translate m := by
    simp [translate, safeBlock, safeOp, Named.Op.lower, opInstr,
      operands, memoryAddresses, power, val, ha]
    omega
  have wr : writesIn candidateWrites translate m := by
    simp [translate, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block translate safe wr, ?_⟩
  simp [translate, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, power, val,
    Range.candidate_eq, one, zero]

/-- Two paid loops on the same width. The only indirect reads are the k tags. -/
theorem candidate_path {a : Bits k} (room : 256 < w.hi) (r : Region w m p a)
    (wide : k+1 ≤ w.width) (base : m 200 = (p : ℤ)) (len : m 201 = (k : ℤ)) :
    ∃ z, Ticket.Path w candidateWrites candidateText m z (15*k+16)
        (PickTicket.tagReads p (List.ofFn a)) ∧
      z 20 = (Range.candidate k (NetTape.word a) : ℤ) ∧ z 22 = 0 ∧ z 23 = 1 := by
  have fit := wide.trans (show w.width ≤ (w.env 0).width by simp only [Window.env]; omega)
  obtain ⟨y, f, power⟩ := scale_path room fit len
  obtain ⟨s, g, saved⟩ := save_path room fit power
  have frame := f.frame.trans g.frame
  have rs := r.frame (frame.mono (candidate_sub.trans active_sub))
  obtain ⟨t, h, val, _, zero, one⟩ := pack_path room rs (by omega)
    ((frame 200 (by simp)).trans base) ((frame 201 (by simp)).trans len)
  obtain ⟨z, j, out⟩ := translate_path room fit (NetTape.word a)
    ((h.frame 204 (by decide)).trans saved) val zero one
  have path := f.seq (g.seq ((Lookup.widenPath h draw_sub).seq j))
  rw [List.append_nil, List.nil_append, List.nil_append] at path
  rw [show 15*k+16 = 2+(1+(6*k+3))+(2+(Draw.ticks k+1)) by unfold Draw.ticks; omega]
  exact ⟨z, path, out⟩

#print axioms candidateText
#print axioms power_path
#print axioms candidate_path
end CVPRelease.NetFront
