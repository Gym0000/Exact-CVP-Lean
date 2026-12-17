import ExactCVP.ReleaseLookupRuns

/-!
# Physical reads of the preprocessing pass

Refine the builder's step bound to an exact count and an ordered list of
indirect loads. The table semantics are supplied separately by `build_runs`.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

namespace Pass

variable {w : Window} {m u : Memory} {E : Finset ℕ} {p q i j n b : ℕ} {ws : List ℕ}

/-- Recover the load observation on a single certified instruction. -/
theorem atom {op : Named.Op (Fin 256)} (f : Build.Trace w E (.atom op) m u 1) :
    Ticket.Path w E (.atom op) m u 1 (Ticket.observe m (op.lower bank 0).instruction) := by
  refine ⟨f.steps, ?_⟩
  rintro P s rfl live placed
  have fetch : P[s.pc]? = some (op.lower bank 0).instruction := by
    simpa [fragment, locations, Event.instruction, Named.Stmt.lower] using
      placed 0 (by simp [fragment, locations, Named.Stmt.lower])
  obtain ⟨z, _, _, _, span⟩ := f.steps s rfl
  have hit := f.writes P s rfl live placed 0 (by decide) s
    ((PMF.mem_support_pure_iff _ _).mpr rfl) live _ fetch
  simpa only [List.append_nil] using
    Ticket.Executed.tick live fetch (span P live placed _ le_rfl).run hit (.done _)

theorem start (h : Prefix.Layout w p q n) (d : Prefix.Descriptor m p q n) :
    ∃ u, Ticket.Path w Prefix.cursorWrites Prefix.start m u 3 [] ∧ Prefix.Cursor 0 n u := by
  let ops : Ops := [.const r[21] 0, .const r[22] 1, .add r[20] r[202] r[21]]
  have room : 256 < w.hi := h.room
  have len : addressBits n ≤ (w.env 0).width := address_word h.count
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock w ops m := by
    simp [ops, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, d.count, len, one, show bits (0 : ℤ) = 0 from rfl]
    omega
  have written : writesIn Prefix.cursorWrites ops m := by
    simp [ops, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block ops safe written, ?_⟩
  constructor <;> simp [ops, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, d.count]

theorem advance (h : Prefix.Layout w p q n) (eq : i+(j+1) = n)
    (c : Prefix.Cursor i (j+1) m) :
    ∃ u, Ticket.Path w Prefix.cursorWrites Prefix.advance m u 2 [] ∧
      Prefix.Cursor (i+1) j u := by
  let ops : Ops := [.add r[21] r[21] r[22], .sub r[20] r[20] r[22]]
  have room : 256 < w.hi := h.room
  have count := h.count
  have idx : addressBits i ≤ (w.env 0).width := address_word (i := i) (by omega)
  have left : bits ((j : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := j+1) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock w ops m := by
    simp [ops, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, c.index, c.one, c.left, idx, left, one]
    omega
  have written : writesIn Prefix.cursorWrites ops m := by
    simp [ops, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block ops safe written, ?_⟩
  constructor <;> simp [ops, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    c.index, c.one, c.left]

/-- The effective address is the original source base plus the current index. -/
theorem fetch (h : Prefix.Layout w p q n) (hi : i < n) (d : Prefix.Descriptor m p q n)
    (c : Prefix.Cursor i j m) (wide : bits (m (p+i)) ≤ (w.env 0).width) :
    ∃ u, Ticket.Path w Prefix.cursorWrites Prefix.fetch m u 2 [(p+i, m (p+i))] ∧
      Prefix.Cursor i j u ∧ u 24 = m (p+i) := by
  have hp := h.src
  have top := h.readEnd
  have a := Build.add_run (m := m) r[23] r[200] r[21] h.room (E := Prefix.cursorWrites)
    (by simp) (by rw [show r[200].val = 200 from rfl, d.src]; exact address_word (by omega))
    (by rw [show r[21].val = 21 from rfl, c.index]; exact address_word (by omega))
  change Build.Trace w _ _ _ (m.update 23 (m 200 + m 21)) 1 at a
  rw [d.src, c.index, ← Nat.cast_add] at a
  let v := m.update 23 ((p+i : ℕ) : ℤ)
  have old : v (p+i) = m (p+i) := by
    simp [v, Finsupp.update_apply, show p+i ≠ 23 by omega]
  have load := Build.load_run (m := v) r[24] r[23] (p+i) h.room (E := Prefix.cursorWrites)
    (by simp) (by simp [v]) (by omega) (by rwa [old])
  have read : Ticket.Path w Prefix.cursorWrites (.atom (.load r[24] r[23])) v
      (v.update 24 (v (p+i))) 1 [(p+i, m (p+i))] := by
    have obs : Ticket.observe v (.load 24 23) = [(p+i, m (p+i))] := by
      have addr : v 23 = ((p+i : ℕ) : ℤ) := by simp [v]
      simp only [Ticket.observe, addr, Int.toNat_natCast, old]
    rw [← obs]
    exact atom load
  refine ⟨_, (atom a).seq read, ?_, by simp [old]⟩
  constructor <;> simp [v, Finsupp.update_apply, c.left, c.index, c.one]

/-- Addition and publication have no indirect loads. The store writes exactly
the new inclusive sum, at the destination offset of the same record. -/
theorem publish (h : Prefix.Layout w p q n) (hi : i < n) (dst : m 201 = (q : ℤ))
    (idx : m 21 = (i : ℤ)) (wide : bits (m 25) ≤ (w.env 0).width) :
    ∃ u, Ticket.Path w (Prefix.stepWrites q n) Prefix.publish m u 2 [] ∧ u 25 = m 25 := by
  have hq := h.dst
  have top := h.writeEnd
  have a := Build.add_run (m := m) r[23] r[201] r[21] h.room (E := Prefix.stepWrites q n)
    (by simp) (by rw [show r[201].val = 201 from rfl, dst]; exact address_word (by omega))
    (by rw [show r[21].val = 21 from rfl, idx]; exact address_word (by omega))
  change Build.Trace w _ _ _ (m.update 23 (m 201 + m 21)) 1 at a
  rw [dst, idx, ← Nat.cast_add] at a
  let v := m.update 23 ((q+i : ℕ) : ℤ)
  have old : v 25 = m 25 := by simp [v, Finsupp.update_apply]
  have store := Build.store_run (m := v) r[23] r[25] (q+i) h.room (E := Prefix.stepWrites q n)
    (by rw [Prefix.mem_stepWrites]; omega) (by simp [v]) (by omega) (old ▸ wide)
  refine ⟨_, (atom a).seq (atom store), ?_⟩
  change (v.update (q+i) (v 25)) 25 = m 25
  simp [Finsupp.update_apply, show 25 ≠ q+i by omega, old]

theorem add_store (h : Prefix.Layout w p q ws.length) (hi : i < ws.length)
    (bounded : ∀ a ∈ ws, a < 2^b) (width : b ≤ w.width)
    (dst : m 201 = (q : ℤ)) (idx : m 21 = (i : ℤ))
    (val : m 24 = (ws[i] : ℤ)) (acc : m 25 = (Prefix.mass ws i : ℤ)) :
    ∃ u, Ticket.Path w (Prefix.stepWrites q ws.length) Prefix.sumStep m u 3 [] ∧
      u 25 = (Prefix.mass ws (i+1) : ℤ) := by
  have wx : bits (m 24) ≤ (w.env 0).width := by
    rw [val]
    exact data_word ((Nat.size_le.mpr (bounded _ (List.getElem_mem hi))).trans width)
  have wa : bits (m 25) ≤ (w.env 0).width := by
    rw [acc]
    exact h.mass_width bounded width i
  have add := Build.add_run (m := m) r[25] r[25] r[24] h.room
    (E := Prefix.stepWrites q ws.length) (by simp) wa wx
  change Build.Trace w _ _ _ (m.update 25 (m 25 + m 24)) 1 at add
  rw [acc, val, ← Nat.cast_add, ← Prefix.mass_succ hi] at add
  let v := m.update 25 (Prefix.mass ws (i+1) : ℤ)
  obtain ⟨u, path, same⟩ := publish (m := v) h hi (by simp [v, Finsupp.update_apply, dst])
    (by simp [v, Finsupp.update_apply, idx]) (by simpa [v] using h.mass_width bounded width (i+1))
  exact ⟨u, (atom add).seq path, same.trans (by simp [v])⟩

end Pass
end CVPRelease.Lookup
