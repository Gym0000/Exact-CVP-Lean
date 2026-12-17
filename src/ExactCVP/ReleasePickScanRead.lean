import ExactCVP.ReleasePickScanLayout

/-! # Charged initialization, address calculation and comparison -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound)
open LinftySVP.Random (bits_mul_le)
variable {m b H k j : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem factor_sizes (hb : bits (b : ℤ) ≤ H) (hn : bits p.num ≤ H) :
    let t := (b : ℤ) + b
    bits t ≤ H+1 ∧ bits (t*t) ≤ 2*H+2 ∧ bits (factor b p) ≤ 3*H+2 := by
  intro t
  have ht : bits t ≤ H+1 := bits_add_bound _ _ hb hb
  have := bits_mul_le t t
  have := bits_mul_le (t*t) p.num
  change _ ∧ _ ∧ bits (t*t*p.num) ≤ _
  omega

theorem cross_sizes (fit : scanBits a b p ≤ H) (r : Fin m) :
    bits ((a r).num * p.den) ≤ 4*H+2 ∧
    bits (factor b p * (a r).den) ≤ 4*H+2 ∧
    bits (difference b p (a r)) ≤ scanWidth H := by
  obtain ⟨⟨⟨hn, hd⟩, all⟩, hb⟩ := scan_le.mp fit
  obtain ⟨an, ad⟩ := all r
  have fac := (factor_sizes hb hn).2.2
  have left := bits_mul_le (a r).num p.den
  have right := bits_mul_le (factor b p) (a r).den
  have l : bits ((a r).num * p.den) ≤ 4*H+2 := by omega
  have w : bits (factor b p * (a r).den) ≤ 4*H+2 := by omega
  exact ⟨l, w, bits_sub_bound _ _ l w⟩

/-- Only the cursor and the remaining count vary between tests. -/
structure Cursor (b : ℕ) (p : Fraction) (k j : ℕ) (u : Memory) : Prop where
  index : u 20 = (k : ℤ)
  left : u 21 = (j : ℤ)
  bound : u 22 = factor b p
  one : u 23 = 1

theorem start_run (l : Layout W d m (scanWidth H)) (h : Input a d b p u)
    (fit : scanBits a b p ≤ H) :
    Runs W (block startOps) u 6 scanWrites (Cursor b p 0 m) := by
  refine Runs.block startOps ?_ ?_ ⟨?_, ?_, ?_, ?_⟩
  · have room := l.room
    have top := CenterRAM.addrWord l.len
    have wide := l.word
    unfold scanWidth at wide
    obtain ⟨⟨⟨hn, _⟩, _⟩, hb⟩ := scan_le.mp fit
    obtain ⟨t, sq, _⟩ := factor_sizes hb hn
    simp at hb
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.len, h.budget, h.sn]
    omega
  · simp [startOps, writesIn, Named.Op.lower, writeAddress, mem_scan]
  all_goals simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.len, h.budget, h.sn, factor]

theorem address_run (l : Layout W d m (scanWidth H)) (h : Input a d b p u)
    (r : Fin m) (c : Cursor b p r.val j u) :
    Runs W (block addressOps) u 4 scanWrites (fun v =>
      Cursor b p r.val j v ∧ v 24 = (d.num r.val : ℤ) ∧ v 25 = (d.den r.val : ℤ)) := by
  refine Runs.block addressOps ?_ ?_ ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have room := l.room
    have lim := l.top
    have pn := l.num r
    have pd := l.den r
    unfold cells Arrays.num Arrays.den at *
    have nb := CenterRAM.addrWord (W := W) (show d.nb ≤ W.hi by omega)
    have ns := CenterRAM.addrWord (W := W) (show d.ns ≤ W.hi by omega)
    have db := CenterRAM.addrWord (W := W) (show d.db ≤ W.hi by omega)
    have ds := CenterRAM.addrWord (W := W) (show d.ds ≤ W.hi by omega)
    have idx := CenterRAM.addrWord (W := W) (r.isLt.le.trans l.len)
    have no := address_word (w := W) (show r.val*d.ns ≤ W.hi by omega)
    have de := address_word (w := W) (show r.val*d.ds ≤ W.hi by omega)
    simp at no de
    simp [addressOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.nb, h.ns, h.db, h.ds, c.index]
    omega
  · simp [addressOps, writesIn, Named.Op.lower, writeAddress, mem_scan]
  all_goals simp [addressOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    c.index, c.left, c.bound, c.one, h.nb, h.ns, h.db, h.ds, Arrays.num, Arrays.den]

/-- Each indirect load is immediately consumed by a multiplication. -/
theorem test_run (l : Layout W d m (scanWidth H)) (h : Input a d b p u)
    (fit : scanBits a b p ≤ H) (sep : Apart d m scanWrites) (r : Fin m)
    (c : Cursor b p r.val j u) (pn : u 24 = (d.num r.val : ℤ))
    (pd : u 25 = (d.den r.val : ℤ)) :
    Runs W (block testOps) u 5 scanWrites (fun v =>
      Cursor b p r.val j v ∧ v 28 = difference b p (a r)) := by
  have ne : d.den r.val ≠ 26 := fun e => sep.den r (e ▸ by decide)
  refine Runs.block testOps ?_ ?_ ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have room := l.room
    have wide := l.word
    unfold scanWidth at wide
    have nt := l.num r
    have dt := l.den r
    have nw := CenterRAM.addrWord nt.le
    have dw := CenterRAM.addrWord dt.le
    obtain ⟨⟨⟨hn, hd⟩, all⟩, hb⟩ := scan_le.mp fit
    obtain ⟨an, ad⟩ := all r
    have fac := (factor_sizes hb hn).2.2
    obtain ⟨left, right, _⟩ := cross_sizes fit r
    simp [testOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, pn, pd, c.bound, h.sd, ne, h.num, h.den]
    omega
  · simp [testOps, writesIn, Named.Op.lower, writeAddress, mem_scan]
  all_goals simp [testOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ne,
    pn, pd, c.index, c.left, c.bound, c.one, h.sd, h.num, h.den, difference]

#print axioms start_run
#print axioms address_run
#print axioms test_run

end CVPRelease.PickScan
