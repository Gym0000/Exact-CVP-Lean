module

public import RSA.RAM.Lib.Matrix.Placement

/-! Constant-offset transfers and single-word arithmetic. Intermediate register
values are used only after the instruction that defines them. -/

public section

namespace RSA.RAM.Lib.Matrix

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives
open Compose

@[expose] def loadOps (a : Slot s) (r : Fin 256) : Ops :=
  [.const r[50] (a.off : ℤ), .add r[50] a.port.reg r[50], .load r r[50]]

@[expose] def storeOps (a : Slot s) (r : Fin 256) : Ops :=
  [.const r[50] (a.off : ℤ), .add r[50] a.port.reg r[50], .store r[50] r]

theorem load_run {l : Layout s} {w : Window} {σ : Store s} {m : Memory}
    (fit : l.Fits w) (rep : l.Rep σ m) (a : Slot s) (ha : l.valid a) (r : Fin 256)
    (width : bits (σ a) ≤ (w.env 0).width) :
    Runs w (block (loadOps a r)) m 3 {50, r.val} (fun u => u r.val = σ a) := by
  have low := fit.low a.port
  have room := fit.room
  have top := fit.addr_lt ha
  have addrLow : 257 < l.addr a := low.trans_le (l.addr_ge a)
  have bankVal := a.port.reg_val fit.arity
  have ptr := rep.ptr a.port
  have data := rep.word a ha
  have offset : addressBits a.off ≤ (w.env 0).width :=
    address_word (by unfold Layout.addr at top; omega)
  have base : addressBits (l.base a.port) ≤ (w.env 0).width :=
    address_word ((l.addr_ge a).trans top.le)
  have sum : bits ((l.base a.port : ℤ) + (a.off : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_add]
    exact address_word top.le
  have sumNat : ((l.base a.port : ℤ) + (a.off : ℤ)).toNat = l.addr a := by
    rw [← Int.natCast_add, Int.toNat_natCast]
    rfl
  have fin := a.port.reg.isLt
  have rlt := r.isLt
  have p50 : a.port.reg.val ≠ 50 := by omega
  have a50 : l.addr a ≠ 50 := by omega
  have pr : a.port.reg.val < w.hi := by omega
  have rr : r.val < w.hi := by omega
  have r50 : 50 < w.hi := by omega
  apply Runs.block (loadOps a r)
  · simp [loadOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, data, p50, a50, pr, rr, r50,
      sumNat, offset, base, sum, top, width]
  · simp [loadOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [loadOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      ptr, data, p50, a50, sumNat]

theorem store_run {l : Layout s} {w : Window} {σ : Store s} {m : Memory}
    (fit : l.Fits w) (rep : l.Rep σ m) (a : Slot s)
    (ha : l.valid a) (write : a.port.writable) (r : Fin 256) (different : r.val ≠ 50)
    (x : ℤ) (value : m r.val = x) (width : bits x ≤ (w.env 0).width) :
    Runs w (block (storeOps a r)) m 3 l.writes (l.Rep (σ.set a x)) := by
  have low := fit.low a.port
  have room := fit.room
  have top := fit.addr_lt ha
  have bankVal := a.port.reg_val fit.arity
  have ptr := rep.ptr a.port
  have offset : addressBits a.off ≤ (w.env 0).width :=
    address_word (by unfold Layout.addr at top; omega)
  have base : addressBits (l.base a.port) ≤ (w.env 0).width :=
    address_word ((l.addr_ge a).trans top.le)
  have sum : bits ((l.base a.port : ℤ) + (a.off : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_add]
    exact address_word top.le
  have sumNat : ((l.base a.port : ℤ) + (a.off : ℤ)).toNat = l.addr a := by
    rw [← Int.natCast_add, Int.toNat_natCast]
    rfl
  have fin := a.port.reg.isLt
  have rlt := r.isLt
  have p50 : a.port.reg.val ≠ 50 := by omega
  have pr : a.port.reg.val < w.hi := by omega
  have rr : r.val < w.hi := by omega
  have r50 : 50 < w.hi := by omega
  have h : Runs w (block (storeOps a r)) m 3 {50, l.addr a} (fun u => u (l.addr a) = x) := by
    apply Runs.block (storeOps a r)
    · simp [storeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, ptr, value, p50, different, pr,
        rr, r50, sumNat, offset, base, sum, top, width]
    · simp [storeOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
        ptr, p50, sumNat]
    · simp [storeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        ptr, value, p50, different, sumNat]
  have sub : {50, l.addr a} ⊆ l.writes := by
    intro i hi
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi :
        i = 50 ∨ i = l.addr a) with rfl | rfl
    · exact l.temps_subset (by simp [mem_temps])
    · exact l.addr_mem ha write
  apply h.mono sub le_rfl
  intro u frame result
  refine ⟨fun p => (frame _ (fun hh => fit.reg_not_mem p (sub hh))).trans (rep.ptr p), ?_⟩
  intro b hb
  by_cases eq : b = a
  · subst b
    simpa using result
  · rw [Store.set_other eq]
    have differentAddr := (fit.addr_ne ha hb write (Ne.symm eq)).symm
    have differentReg : l.addr b ≠ 50 := by
      have := (fit.low b.port).trans_le (l.addr_ge b)
      omega
    exact (frame _ (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or]
      using (And.intro differentReg differentAddr))).trans (rep.word b hb)

theorem Layout.Rep.frame_temps {l : Layout s} {w : Window} {σ : Store s} {m u : Memory}
    {E : Finset ℕ} (rep : l.Rep σ m) (fit : l.Fits w) (frame : SameOutside E m u)
    (sub : E ⊆ temps) : l.Rep σ u :=
  ⟨fun p => (frame _ (fun h => fit.reg_not_mem p (l.temps_subset (sub h)))).trans (rep.ptr p),
    fun a ha => (frame _ (fun h => fit.addr_not_temp a (sub h))).trans (rep.word a ha)⟩

theorem load_writes {r : Fin 256} (hr : r.val ∈ temps) : {50, r.val} ⊆ temps := by
  intro i hi
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi :
      i = 50 ∨ i = r.val) with rfl | rfl
  · simp
  · exact hr

@[expose] def putText (a : Slot s) (x : ℤ) : Text :=
  .seq (.atom (.const r[40] x)) (block (storeOps a r[40]))

theorem put_run {l : Layout s} {w : Window} {σ : Store s} {m : Memory}
    (fit : l.Fits w) (rep : l.Rep σ m) (a : Slot s) (ha : l.valid a)
    (write : a.port.writable) (x : ℤ) (wx : bits x ≤ (w.env 0).width) :
    Runs w (putText a x) m 4 l.writes (l.Rep (σ.set a x)) := by
  have room : 40 < w.hi := by have := fit.room; omega
  have cn : Runs w (.atom (.const r[40] x)) m 1 {40} (fun u => u 40 = x) := by
    apply Runs.atom
    · intro d; simp [Named.Op.lower]
    · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, wx, room]
    · simp [Named.Op.lower, Op.writeAddress]
    · simp [Named.Op.lower, Op.eval]
  have sub : ({40} : Finset ℕ) ⊆ temps := by simp
  refine (cn.seq (fun u frame eq =>
    store_run fit (rep.frame_temps fit frame sub) a ha write r[40] (by decide) x eq wx)).mono
    (Finset.union_subset (sub.trans l.temps_subset) Finset.Subset.rfl) le_rfl (fun _ _ h => h)

inductive ZOp where
  | add | sub | mul | div

@[expose] def ZOp.inst (op : ZOp) : Named.Op (Fin 256) := match op with
  | .add => .add r[40] r[40] r[41]
  | .sub => .sub r[40] r[40] r[41]
  | .mul => .mul r[40] r[40] r[41]
  | .div => .ediv r[40] r[40] r[41]

@[expose] def ZOp.val : ZOp → ℤ → ℤ → ℤ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

@[expose] def zText (op : ZOp) (a b d : Slot s) : Text :=
  .seq (block (loadOps a r[40])) (
  .seq (block (loadOps b r[41])) (
  .seq (.atom op.inst) (block (storeOps d r[40]))))

theorem zText_clean (op : ZOp) (a b d : Slot s) :
    coinFree (lowered (zText op a b d)) = true := by
  cases op <;> rfl

theorem zcore_run {w : Window} {m : Memory} (room : 257 < w.hi)
    (op : ZOp) (x y : ℤ) (hx : m 40 = x) (hy : m 41 = y)
    (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width) :
    Runs w (.atom op.inst) m 1 {40} (fun u => u 40 = op.val x y) := by
  have a : 40 < w.hi := by omega
  have b : 41 < w.hi := by omega
  apply Runs.atom
  · cases op <;> intro d <;> simp [ZOp.inst, Named.Op.lower]
  · cases op <;> simp [ZOp.inst, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, hx, hy, wx, wy, a, b]
  · cases op <;> simp [ZOp.inst, Named.Op.lower, Op.writeAddress]
  · cases op <;> simp [ZOp.inst, ZOp.val, Named.Op.lower, Op.eval, hx, hy]

theorem z_run {l : Layout s} {w : Window} {σ : Store s} {m : Memory}
    (fit : l.Fits w) (rep : l.Rep σ m) (op : ZOp) {a b d : Slot s}
    (ha : l.valid a) (hb : l.valid b) (hd : l.valid d) (write : d.port.writable)
    (wa : bits (σ a) ≤ (w.env 0).width) (wb : bits (σ b) ≤ (w.env 0).width)
    (wd : bits (op.val (σ a) (σ b)) ≤ (w.env 0).width) :
    Runs w (zText op a b d) m 10 l.writes (l.Rep (σ.set d (op.val (σ a) (σ b)))) := by
  have aSub := load_writes (r := r[40]) (by simp)
  have bSub := load_writes (r := r[41]) (by simp)
  have cSub : ({40} : Finset ℕ) ⊆ temps := by simp
  have first : Runs w (block (loadOps a r[40])) m 3 l.writes
      (fun u => l.Rep σ u ∧ u 40 = σ a) :=
    (load_run fit rep a ha r[40] wa).mono (aSub.trans l.temps_subset) le_rfl
      (fun _ frame v => ⟨rep.frame_temps fit frame aSub, v⟩)
  apply first.seq_same (j := 7)
  intro u _ ⟨ru, ux⟩
  have second : Runs w (block (loadOps b r[41])) u 3 l.writes
      (fun v => l.Rep σ v ∧ v 40 = σ a ∧ v 41 = σ b) :=
    (load_run fit ru b hb r[41] wb).mono (bSub.trans l.temps_subset) le_rfl
      (fun _ frame value => ⟨ru.frame_temps fit frame bSub, (frame 40 (by decide)).trans ux, value⟩)
  apply second.seq_same (j := 4)
  intro v _ ⟨rv, vx, vy⟩
  have core : Runs w (.atom op.inst) v 1 l.writes
      (fun t => l.Rep σ t ∧ t 40 = op.val (σ a) (σ b)) :=
    (zcore_run fit.room op _ _ vx vy wa wb).mono (cSub.trans l.temps_subset) le_rfl
      (fun _ f value => ⟨rv.frame_temps fit f cSub, value⟩)
  exact core.seq_same (fun _ _ ⟨rt, value⟩ =>
    store_run fit rt d hd write r[40] (by decide) _ value wd)

end RSA.RAM.Lib.Matrix
