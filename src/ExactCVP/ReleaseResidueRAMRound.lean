import ExactCVP.ReleaseResidueRAMTrace

/-! Inspect actual fetches at an arbitrary iteration of the digit loop. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

variable {q : ℕ → LinftySVP.Algorithm.State} {ops : ℕ → LinftySVP.Algorithm.Instr}
    {L cells d base k ptr j t p : ℕ}

namespace Trace

private theorem fetched (tr : Trace P s z L cells d q ops)
    (code : At P base (fragment ctl (lowered digitLoop) base))
    (h : k < L) (r : ℕ) (hr : r < 10) (pc : (q k).pc = base+r)
    {op : LinftySVP.Algorithm.Instr}
    (eq : (fragment ctl (lowered digitLoop) base)[r]? = some op) :
    ops k = op ∧ q (k+1) = LinftySVP.Algorithm.deterministicState (q k) op := by
  have val := tr.fetch k h
  rw [pc, code r (by change r < 10; exact hr), eq] at val
  have he := Option.some.inj val.symm
  exact ⟨he, by rw [tr.next k h, he]⟩

theorem exit (tr : Trace P s z L cells d q ops)
    (code : At P base (fragment ctl (lowered digitLoop) base))
    (time : k+3 ≤ L) (pc : (q k).pc = base) (off : (q k).mem 22 = 0) :
    ∀ i < 3, ops (k+i) ≠ .store 21 24 := by
  obtain ⟨o0, a⟩ := tr.fetched code (k := k) (by omega) 0 (by decide) pc
    (op := .jmpPos 22 (base+3)) rfl
  have pc1 : (q (k+1)).pc = base+1 := by
    rw [a]
    change (if 0 < (q k).mem 22 then base+3 else (q k).pc+1) = _
    simp [off, pc]
  obtain ⟨o1, b⟩ := tr.fetched code (by omega) 1 (by decide) pc1 (op := .const 256 1) rfl
  have pc2 : (q (k+2)).pc = base+2 := by rw [b]; exact congrArg Nat.succ pc1
  obtain ⟨o2, _⟩ := tr.fetched code (by omega) 2 (by decide) pc2
    (op := .jmpPos 256 (base+10)) rfl
  intro i hi
  interval_cases i <;> simp [o0, o1, o2]

/-- There is exactly one physical store in these eight steps. Register 24
already holds the remainder and register 21 has not yet advanced. -/
theorem round (tr : Trace P s z L cells d q ops)
    (code : At P base (fragment ctl (lowered digitLoop) base))
    (time : k+8 ≤ L) (pc : (q k).pc = base) (c : Cursor (q k).mem p ptr (j+1) t)
    (free : ptr ∉ scratch) (abi : ptr < 210 ∨ 225 < ptr) :
    (q (k+8)).pc = base ∧ Cursor (q (k+8)).mem p (ptr+1) j (t/p) ∧
    (q (k+2)).mem 21 = (ptr : ℤ) ∧ (q (k+2)).mem 24 = ((t%p : ℕ) : ℤ) ∧
    ∀ i < 8, ops (k+i) = .store 21 24 ↔ i = 2 := by
  obtain ⟨o0, a⟩ := tr.fetched code (k := k) (by omega) 0 (by decide) pc
    (op := .jmpPos 22 (base+3)) rfl
  have pc1 : (q (k+1)).pc = base+3 := by
    rw [a]
    change (if 0 < (q k).mem 22 then base+3 else (q k).pc+1) = _
    rw [ite_eq_left (by rw [c.left]; omega)]
  obtain ⟨o1, b⟩ := tr.fetched code (by omega) 3 (by decide) pc1 (op := .emod 24 20 221) rfl
  have pc2 : (q (k+2)).pc = base+4 := by rw [b]; exact congrArg Nat.succ pc1
  obtain ⟨o2, e⟩ := tr.fetched code (by omega) 4 (by decide) pc2 (op := .store 21 24) rfl
  have pc3 : (q (k+3)).pc = base+5 := by rw [e]; exact congrArg Nat.succ pc2
  obtain ⟨o3, f⟩ := tr.fetched code (by omega) 5 (by decide) pc3 (op := .ediv 20 20 221) rfl
  have pc4 : (q (k+4)).pc = base+6 := by rw [f]; exact congrArg Nat.succ pc3
  obtain ⟨o4, g⟩ := tr.fetched code (by omega) 6 (by decide) pc4 (op := .add 21 21 23) rfl
  have pc5 : (q (k+5)).pc = base+7 := by rw [g]; exact congrArg Nat.succ pc4
  obtain ⟨o5, h⟩ := tr.fetched code (by omega) 7 (by decide) pc5 (op := .sub 22 22 23) rfl
  have pc6 : (q (k+6)).pc = base+8 := by rw [h]; exact congrArg Nat.succ pc5
  obtain ⟨o6, r⟩ := tr.fetched code (by omega) 8 (by decide) pc6 (op := .const 256 1) rfl
  have pc7 : (q (k+7)).pc = base+9 := by rw [r]; exact congrArg Nat.succ pc6
  obtain ⟨o7, y⟩ := tr.fetched code (by omega) 9 (by decide) pc7 (op := .jmpPos 256 base) rfl
  have head : (q (k+2)).mem = (q k).mem.update 24 ((q k).mem 20 % (q k).mem 221) := by
    rw [b, a]
    rfl
  have mem : (q (k+8)).mem = (evalBlock putDigit (q k).mem).update ctl 1 := by
    rw [y, r, h, g, f, e, b, a]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [y]
    change (if 0 < (q (k+7)).mem 256 then base else (q (k+7)).pc+1) = _
    have one : (q (k+7)).mem 256 = 1 := by
      rw [r]
      change ((q (k+6)).mem.update 256 1) 256 = 1
      simp
    simp [one]
  · rw [mem]
    apply Cursor.back
    rw [mem_scratch] at free
    have ne20 : 20 ≠ ptr := by omega
    have ne21 : 21 ≠ ptr := by omega
    have ne22 : 22 ≠ ptr := by omega
    have ne23 : 23 ≠ ptr := by omega
    have ne221 : 221 ≠ ptr := by omega
    constructor <;> simp [putDigit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.next, c.value, c.left, c.one, c.modulus, ne20, ne21, ne22, ne23, ne221]
  · simp [head, Finsupp.update_apply, c.next]
  · simp [head, c.value, c.modulus]
  · intro i hi
    interval_cases i <;> simp [o0, o1, o2, o3, o4, o5, o6, o7]

end Trace

#print axioms Trace.round

end CVPRelease.ResidueRAM
