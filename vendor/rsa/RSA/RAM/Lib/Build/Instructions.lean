module

public import RSA.RAM.Lib.Build.Trace

/-! Single instructions and base-plus-offset access in the library bank. -/

public section

namespace RSA.RAM.Lib.Build

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered
open scoped RSA.Machine.Primitives

abbrev addrReg := r[20]
abbrev valueReg := r[21]
abbrev savedReg := r[22]
abbrev srcReg := r[200]
abbrev dstReg := r[201]
abbrev tmpReg := r[202]

theorem reg_lt {w : Window} (hw : ctl < w.hi) (r : Fin 256) : r.val < w.hi :=
  r.isLt.trans hw

theorem addr_bits {w : Window} {i : ℕ} (hi : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width := by
  have h := Nat.size_le_size hi
  change i.size ≤ w.width + (max w.hi 0).size + 2
  simpa using h.trans (by omega : w.hi.size ≤ w.width + w.hi.size + 2)

theorem data_bits {w : Window} {z : ℤ} (h : bits z ≤ w.width) : bits z ≤ (w.env 0).width :=
  h.trans (by simp only [Window.env]; omega)

@[local simp] theorem bank_address (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

theorem const_run {w : Window} {E : Finset ℕ} {m : Memory} (d : Fin 256) (z : ℤ)
    (hw : ctl < w.hi) (hd : d.val ∈ E) (hz : bits z ≤ (w.env 0).width) :
    Trace w E (.atom (.const d z)) m (m.update d.val z) 1 := by
  suffices h : Trace w E (.atom (.const d z)) m (((Named.Op.const d z).lower bank 0).eval m false) 1 by
    simpa [Named.Op.lower, Op.eval] using h
  apply Trace.atom
  · intro a h; cases h
  · simpa [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands] using
      And.intro (reg_lt hw d) hz
  · simpa [Named.Op.lower, Op.writeAddress] using hd

theorem add_run {w : Window} {E : Finset ℕ} {m : Memory} (d a b : Fin 256)
    (hw : ctl < w.hi) (hd : d.val ∈ E)
    (ha : bits (m a.val) ≤ (w.env 0).width) (hb : bits (m b.val) ≤ (w.env 0).width) :
    Trace w E (.atom (.add d a b)) m (m.update d.val (m a.val + m b.val)) 1 := by
  suffices h : Trace w E (.atom (.add d a b)) m (((Named.Op.add d a b).lower bank 0).eval m false) 1 by
    simpa [Named.Op.lower, Op.eval] using h
  apply Trace.atom
  · intro a h; cases h
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
      reg_lt hw d, reg_lt hw a, reg_lt hw b, ha, hb]
  · simpa [Named.Op.lower, Op.writeAddress] using hd

theorem sub_run {w : Window} {E : Finset ℕ} {m : Memory} (d a b : Fin 256)
    (hw : ctl < w.hi) (hd : d.val ∈ E)
    (ha : bits (m a.val) ≤ (w.env 0).width) (hb : bits (m b.val) ≤ (w.env 0).width) :
    Trace w E (.atom (.sub d a b)) m (m.update d.val (m a.val - m b.val)) 1 := by
  suffices h : Trace w E (.atom (.sub d a b)) m (((Named.Op.sub d a b).lower bank 0).eval m false) 1 by
    simpa [Named.Op.lower, Op.eval] using h
  apply Trace.atom
  · intro a h; cases h
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
      reg_lt hw d, reg_lt hw a, reg_lt hw b, ha, hb]
  · simpa [Named.Op.lower, Op.writeAddress] using hd

theorem mul_run {w : Window} {E : Finset ℕ} {m : Memory} (d a b : Fin 256)
    (hw : ctl < w.hi) (hd : d.val ∈ E)
    (ha : bits (m a.val) ≤ (w.env 0).width) (hb : bits (m b.val) ≤ (w.env 0).width) :
    Trace w E (.atom (.mul d a b)) m (m.update d.val (m a.val * m b.val)) 1 := by
  suffices h : Trace w E (.atom (.mul d a b)) m (((Named.Op.mul d a b).lower bank 0).eval m false) 1 by
    simpa [Named.Op.lower, Op.eval] using h
  apply Trace.atom
  · intro a h; cases h
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
      reg_lt hw d, reg_lt hw a, reg_lt hw b, ha, hb]
  · simpa [Named.Op.lower, Op.writeAddress] using hd

theorem load_run {w : Window} {E : Finset ℕ} {m : Memory} (d b : Fin 256) (p : ℕ)
    (hw : ctl < w.hi) (hd : d.val ∈ E) (hp : m b.val = (p : ℤ)) (top : p < w.hi)
    (hword : bits (m p) ≤ (w.env 0).width) :
    Trace w E (.atom (.load d b)) m (m.update d.val (m p)) 1 := by
  have h := Trace.atom (w := w) (E := E) (m := m) (.load d b)
    (fun a h => by cases h) (by
      simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
        reg_lt hw d, reg_lt hw b, hp, top, show addressBits p ≤ (w.env 0).width from addr_bits top.le, hword]) (by
      simpa [Named.Op.lower, Op.writeAddress] using hd)
  simpa [Named.Op.lower, Op.eval, hp] using h

theorem store_run {w : Window} {E : Finset ℕ} {m : Memory} (d b : Fin 256) (p : ℕ)
    (hw : ctl < w.hi) (hd : p ∈ E) (hp : m d.val = (p : ℤ)) (top : p < w.hi)
    (hword : bits (m b.val) ≤ (w.env 0).width) :
    Trace w E (.atom (.store d b)) m (m.update p (m b.val)) 1 := by
  have h := Trace.atom (w := w) (E := E) (m := m) (.store d b)
    (fun a h => by cases h) (by
      simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands,
        reg_lt hw d, reg_lt hw b, hp, top, show addressBits p ≤ (w.env 0).width from addr_bits top.le, hword]) (by
      simpa [Named.Op.lower, Op.writeAddress, hp] using hd)
  simpa [Named.Op.lower, Op.eval, hp] using h

theorem addr_temp : addrReg.val ∈ temps := by
  simp [temps]
theorem value_temp : valueReg.val ∈ temps := by
  simp [temps]
theorem saved_temp : savedReg.val ∈ temps := by
  simp [temps]
theorem ctl_temp : ctl ∈ temps := by change 256 ∈ temps; simp [temps]

theorem temp_lt {a : ℕ} (h : a ∈ temps) : a ≤ 256 := by
  simp only [temps, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h
  omega

/-- Put a base-plus-offset address in a caller-selected scratch register. -/
@[expose] def addressText (d base : Fin 256) (i : ℕ) : Text :=
  .seq (.atom (.const d (i : ℤ))) (.atom (.add d base d))

theorem address_run {w : Window} {E : Finset ℕ} {m : Memory} (d base : Fin 256) (p i : ℕ)
    (hw : ctl < w.hi) (hd : d.val ∈ E) (distinct : base.val ≠ d.val)
    (hp : m base.val = (p : ℤ)) (top : p+i ≤ w.hi) :
    Trace w E (addressText d base i) m (m.update d.val ((p+i : ℕ) : ℤ)) 2 := by
  let u := m.update d.val (i : ℤ)
  have cu := const_run (m := m) d (i : ℤ) hw hd (addr_bits (by omega))
  have ha : u base.val = (p : ℤ) := by simp [u, Finsupp.update_apply, distinct, hp]
  have hb : u d.val = (i : ℤ) := by simp [u]
  have au := add_run (m := u) d base d hw hd
    (by rw [ha]; exact addr_bits (w := w) (i := p) (by omega))
    (by rw [hb]; exact addr_bits (w := w) (i := i) (by omega))
  rw [ha, hb, ← Nat.cast_add, Finsupp.update_idem] at au
  exact cu.seq au

@[expose] def readText (d base : Fin 256) (i : ℕ) : Text :=
  .seq (addressText addrReg base i) (.atom (.load d addrReg))

@[expose] def writeText (base : Fin 256) (i : ℕ) : Text :=
  .seq (addressText addrReg base i) (.atom (.store addrReg valueReg))

theorem read_run {w : Window} {m : Memory} (d base : Fin 256) (p i : ℕ)
    (hw : ctl < w.hi) (hd : d.val ∈ temps) (distinct : base.val ≠ addrReg.val)
    (hp : m base.val = (p : ℤ)) (low : 257 < p) (top : p+i < w.hi)
    (hword : bits (m (p+i)) ≤ (w.env 0).width) :
    Trace w temps (readText d base i) m
      ((m.update addrReg.val ((p+i : ℕ) : ℤ)).update d.val (m (p+i))) 3 := by
  let u := m.update addrReg.val ((p+i : ℕ) : ℤ)
  have ha : u addrReg.val = ((p+i : ℕ) : ℤ) := by simp [u]
  have hv : u (p+i) = m (p+i) := by
    simp [u, Finsupp.update_apply, show p+i ≠ addrReg.val by change p+i ≠ 20; omega]
  have read := load_run (m := u) d addrReg (p+i) hw hd ha top (by simpa only [hv] using hword)
  rw [hv] at read
  exact (address_run addrReg base p i hw addr_temp distinct hp top.le).seq read

theorem write_run {w : Window} {E : Finset ℕ} {m : Memory} (base : Fin 256) (p i : ℕ)
    (hw : ctl < w.hi) (ha : addrReg.val ∈ E) (hd : p+i ∈ E)
    (distinct : base.val ≠ addrReg.val) (hp : m base.val = (p : ℤ)) (top : p+i < w.hi)
    (hword : bits (m valueReg.val) ≤ (w.env 0).width) :
    Trace w E (writeText base i) m
      ((m.update addrReg.val ((p+i : ℕ) : ℤ)).update (p+i) (m valueReg.val)) 3 := by
  let u := m.update addrReg.val ((p+i : ℕ) : ℤ)
  have addr : u addrReg.val = ((p+i : ℕ) : ℤ) := by simp [u]
  have hv : u valueReg.val = m valueReg.val := by
    simp [u, Finsupp.update_apply, show valueReg.val ≠ addrReg.val by decide]
  have store := store_run (m := u) addrReg valueReg (p+i) hw hd addr top
    (by simpa only [hv] using hword)
  rw [hv] at store
  exact (address_run addrReg base p i hw ha distinct hp top.le).seq store

theorem clean_seq {a b : Text} (ha : RSA.Machine.Primitives.coinFree (lowered a) = true)
    (hb : RSA.Machine.Primitives.coinFree (lowered b) = true) :
    RSA.Machine.Primitives.coinFree (lowered (.seq a b)) = true := by
  simp [Named.Stmt.lower, RSA.Machine.Primitives.coinFree, ha, hb]

theorem clean_if (r : Fin 256) {a b : Text} (ha : RSA.Machine.Primitives.coinFree (lowered a) = true)
    (hb : RSA.Machine.Primitives.coinFree (lowered b) = true) :
    RSA.Machine.Primitives.coinFree (lowered (.ifPos r a b)) = true := by
  simp [Named.Stmt.lower, RSA.Machine.Primitives.coinFree, ha, hb]

end RSA.RAM.Lib.Build
