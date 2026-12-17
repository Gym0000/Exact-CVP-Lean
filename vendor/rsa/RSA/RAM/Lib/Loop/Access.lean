module

public import RSA.RAM.Lib.Loop.Table

/-! Small dynamic leaves. Their frame excludes the traversal index. -/

@[expose] public section

namespace RSA.RAM.Lib.Loop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives Compose

def leafRegs : Finset ℕ := rg 20 160 ∪ {ctl}

@[simp] theorem mem_leafRegs {i : ℕ} : i ∈ leafRegs ↔ 20 ≤ i ∧ i < 180 ∨ i = ctl := by
  simp [leafRegs, mem_rg, or_comm]

theorem leafRegs_sub : leafRegs ⊆ temps := by
  intro i hi
  rcases mem_leafRegs.mp hi with h | rfl
  · simp only [mem_temps]; omega
  · exact ctl_mem_temps

theorem index_not_leaf : 180 ∉ leafRegs := by
  rw [mem_leafRegs]
  change ¬ (20 ≤ 180 ∧ 180 < 180 ∨ 180 = 256)
  omega

theorem branch_run {w : Window} {m : Memory} {r : Fin 256} {a b : Text}
    {E : Finset ℕ} {t : ℕ} {P : Memory → Prop}
    (room : ctl < w.hi) (ctrl : ctl ∈ E) (wide : bits (m r.val) ≤ (w.env 0).width)
    (stable : ∀ u, P u → P (u.update ctl 1))
    (yes : 0 < m r.val → Runs w a m t E P)
    (no : ¬0 < m r.val → Runs w b m t E P) :
    Runs w (.ifPos r a b) m (t+3) E P := by
  by_cases on : 0 < m r.val
  · obtain ⟨u,k,path,hk,out,fr,pre⟩ := yes on
    have trace := (show Build.Trace w E a m u k from ⟨path,fr,pre⟩).ifPos
      (b := b) on room wide
    exact ⟨u,1+k,trace.steps,by omega,out,trace.frame,trace.writes⟩
  · obtain ⟨u,k,path,hk,out,fr,pre⟩ := no on
    have trace := (show Build.Trace w E b m u k from ⟨path,fr,pre⟩).ifNonpos
      (a := a) on room wide ctrl
    exact ⟨_,1+k+2,trace.steps,by omega,stable u out,trace.frame,trace.writes⟩

def readAt (base index : Fin 256) : Text :=
  .seq (.atom (.add r[20] base index)) (.atom (.load r[21] r[20]))

theorem readAt_run {w : Window} {m : Memory} {p i : ℕ} (base index : Fin 256)
    (room : ctl < w.hi) (low : 257 < p) (top : p+i < w.hi)
    (ptr : m base.val = (p : ℤ)) (idx : m index.val = (i : ℤ))
    (wide : bits (m (p+i)) ≤ (w.env 0).width) :
    Runs w (readAt base index) m 2 leafRegs (fun u => u 21 = m (p+i)) := by
  have first := Build.add_run (m := m) r[20] base index room (E := leafRegs) (by simp)
    (ptr ▸ address_word (i := p) (by omega)) (idx ▸ address_word (i := i) (by omega))
  rw [ptr,idx,← Nat.cast_add] at first
  let u := m.update 20 ((p+i : ℕ) : ℤ)
  have old : u (p+i) = m (p+i) := by simp [u,Finsupp.update_apply,show p+i ≠ 20 by omega]
  have second := Build.load_run (m := u) r[21] r[20] (p+i) room (E := leafRegs) (by simp)
    (by simp [u]) top (old ▸ wide)
  have run := first.seq second
  exact Matrix.RT.trace_run run (by simp [old])

def loadIndex (addr dst base : Fin 256) : Text :=
  .seq (.atom (.add addr base r[180])) (.atom (.load dst addr))

theorem loadIndex_run {w : Window} {m : Memory} {E : Finset ℕ} {p i : ℕ}
    (addr dst base : Fin 256) (room : ctl < w.hi) (low : 257 < p) (top : p+i < w.hi)
    (ha : addr.val ∈ E) (hd : dst.val ∈ E) (ptr : m base.val = (p : ℤ)) (idx : m 180 = (i : ℤ))
    (wide : bits (m (p+i)) ≤ (w.env 0).width) :
    Build.Trace w E (loadIndex addr dst base) m
      ((m.update addr.val ((p+i : ℕ) : ℤ)).update dst.val (m (p+i))) 2 := by
  have first := Build.add_run (m := m) addr base r[180] room ha
    (ptr ▸ address_word (i := p) (by omega)) (idx ▸ address_word (i := i) (by omega))
  rw [ptr,idx,← Nat.cast_add] at first
  let u := m.update addr.val ((p+i : ℕ) : ℤ)
  have old : u (p+i) = m (p+i) := by
    have h := addr.isLt
    simp [u,Finsupp.update_apply,show p+i ≠ addr.val by omega]
  have second := Build.load_run (m := u) dst addr (p+i) room hd (by simp [u]) top (old ▸ wide)
  rw [old] at second
  exact first.seq second

theorem readConst_run {w : Window} {m : Memory} {E : Finset ℕ} {p i : ℕ}
    (dst base : Fin 256) (room : ctl < w.hi) (low : 257 < p) (top : p+i < w.hi)
    (ha : 20 ∈ E) (hd : dst.val ∈ E) (ne : base.val ≠ 20) (ptr : m base.val = (p : ℤ))
    (wide : bits (m (p+i)) ≤ (w.env 0).width) :
    Build.Trace w E (Build.readText dst base i) m
      ((m.update 20 ((p+i : ℕ) : ℤ)).update dst.val (m (p+i))) 3 := by
  let u := m.update 20 ((p+i : ℕ) : ℤ)
  have old : u (p+i) = m (p+i) := by simp [u,Finsupp.update_apply,show p+i ≠ 20 by omega]
  have second := Build.load_run (m := u) dst r[20] (p+i) room hd (by simp [u]) top (old ▸ wide)
  rw [old] at second
  exact (Build.address_run (m := m) r[20] base p i room ha ne ptr top.le).seq second

theorem ediv_run {w : Window} {E : Finset ℕ} {m : Memory} (d a b : Fin 256)
    (room : ctl < w.hi) (dest : d.val ∈ E)
    (ha : bits (m a.val) ≤ (w.env 0).width) (hb : bits (m b.val) ≤ (w.env 0).width) :
    Build.Trace w E (.atom (.ediv d a b)) m (m.update d.val (m a.val / m b.val)) 1 := by
  have h := Build.Trace.atom (w := w) (E := E) (m := m) (.ediv d a b)
    (fun _ h => by cases h) (by
      simp [safeOp,Named.Op.lower,Op.instruction,memoryAddresses,operands,
        Build.reg_lt room d,Build.reg_lt room a,Build.reg_lt room b,ha,hb])
    (by simpa [Named.Op.lower,Op.writeAddress] using dest)
  simpa [Named.Op.lower,Op.eval] using h

theorem emod_run {w : Window} {E : Finset ℕ} {m : Memory} (d a b : Fin 256)
    (room : ctl < w.hi) (dest : d.val ∈ E)
    (ha : bits (m a.val) ≤ (w.env 0).width) (hb : bits (m b.val) ≤ (w.env 0).width) :
    Build.Trace w E (.atom (.emod d a b)) m (m.update d.val (m a.val % m b.val)) 1 := by
  have h := Build.Trace.atom (w := w) (E := E) (m := m) (.emod d a b)
    (fun _ h => by cases h) (by
      simp [safeOp,Named.Op.lower,Op.instruction,memoryAddresses,operands,
        Build.reg_lt room d,Build.reg_lt room a,Build.reg_lt room b,ha,hb])
    (by simpa [Named.Op.lower,Op.writeAddress] using dest)
  simpa [Named.Op.lower,Op.eval] using h

theorem address_diff {w : Window} {a b : ℕ} (ha : a ≤ w.hi) (hb : b ≤ w.hi) :
    bits ((a : ℤ)-b) ≤ (w.env 0).width := by
  have h := bits_sub_bound (a : ℤ) (b : ℤ) (address_bits_le ha) (address_bits_le hb)
  exact h.trans (by simp only [Window.env,Nat.max_zero]; omega)

def gridText (stride : ℕ) : Text := block
  [.const r[30] (stride : ℤ), .ediv r[31] r[180] r[30], .emod r[32] r[180] r[30]]

theorem grid_run {w : Window} {m : Memory} {i n : ℕ}
    (room : ctl < w.hi) (hi : i ≤ w.hi) (hn : n ≤ w.hi) (idx : m 180 = (i : ℤ)) :
    Runs w (gridText n) m 3 leafRegs
      (fun u => u 30 = (n : ℤ) ∧ u 31 = ((i/n : ℕ) : ℤ) ∧ u 32 = ((i%n : ℕ) : ℤ)) := by
  have wi : addressBits i ≤ (w.env 0).width := address_word hi
  have wn : addressBits n ≤ (w.env 0).width := address_word hn
  apply Runs.block
  · simp [safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,idx,wi,wn,Build.reg_lt room r[30],Build.reg_lt room r[31],
      Build.reg_lt room r[32],Build.reg_lt room r[180]]
  · simp [writesIn,Named.Op.lower,Op.writeAddress]
  · simp [evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,idx,Int.natCast_ediv,Int.natCast_emod]

def zeroFlag (reg : Fin 256) : Text :=
  .ifPos reg (.atom (.const r[21] 0))
    (.seq (block [.const r[35] 0, .sub r[35] r[35] reg])
      (.ifPos r[35] (.atom (.const r[21] 0)) (.atom (.const r[21] 1))))

theorem zeroFlag_run {w : Window} {m : Memory} (reg : Fin 256)
    (room : ctl < w.hi) (ne : reg.val ≠ 35) (width : bits (m reg.val) ≤ (w.env 0).width) :
    Runs w (zeroFlag reg) m 9 leafRegs (fun u => u 21 = if m reg.val = 0 then 1 else 0) := by
  have one : bits (1 : ℤ) ≤ (w.env 0).width :=
    address_word (i := 1) (by change 256 < w.hi at room; omega)
  have stable (u : Memory) (h : u 21 = if m reg.val = 0 then 1 else 0) :
      (u.update ctl 1) 21 = if m reg.val = 0 then 1 else 0 := by
    simpa [Finsupp.update_apply,show (21 : ℕ) ≠ ctl by decide] using h
  apply branch_run (t := 6) room (by simp) width stable
  · intro on
    have tr := Build.const_run (m := m) r[21] 0 room (E := leafRegs) (by simp) (Nat.zero_le _)
    exact (Matrix.RT.trace_run tr (by simp [show m reg.val ≠ 0 by omega])).mono
      Finset.Subset.rfl (by decide) (fun _ _ h => h)
  · intro off
    have neg : Runs w (block [.const r[35] 0,.sub r[35] r[35] reg]) m 2 leafRegs
        (fun u => u 35 = -m reg.val) := by
      apply Runs.block
      · simp [safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,memoryAddresses,operands,
          Finsupp.update_apply,ne,width,Build.reg_lt room r[35],Build.reg_lt room reg,
          show bits (0 : ℤ) = 0 from rfl]
      · simp [writesIn,Named.Op.lower,Op.writeAddress]
      · simp [evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,ne]
    apply neg.seq_same (j := 4)
    intro u _ hu
    have wide : bits (u 35) ≤ (w.env 0).width := by
      rw [hu]
      simpa [bits,FasterSVP.RAM.bits] using width
    apply branch_run (t := 1) room (by simp) wide stable
    · intro on
      have tr := Build.const_run (m := u) r[21] 0 room (E := leafRegs) (by simp) (Nat.zero_le _)
      exact Matrix.RT.trace_run tr (by simp [show m reg.val ≠ 0 by rw [hu] at on; omega])
    · intro hn
      have tr := Build.const_run (m := u) r[21] 1 room (E := leafRegs) (by simp) one
      exact Matrix.RT.trace_run tr (by simp [show m reg.val = 0 by rw [hu] at hn; omega])

end RSA.RAM.Lib.Loop
