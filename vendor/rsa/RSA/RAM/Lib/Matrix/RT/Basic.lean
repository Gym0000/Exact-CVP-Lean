module

public import RSA.RAM.Lib.Matrix.Cells
public import RSA.RAM.Lib.Build.Instructions

/-! Straight-line composition for the runtime matrix fragments. -/

@[expose] public section

namespace RSA.RAM.Lib.Matrix.RT

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives Compose

variable {s : ℕ}

def chain (xs : List Text) : Text := xs.foldr (fun x y => .seq x y) .skip

theorem runs_last {w : Window} {m : Memory} {E : Finset ℕ} {t : Text} {k : ℕ}
    {P : Memory → Prop} (h : Runs w t m k E P) : Runs w (.seq t .skip) m k E P := by
  simpa only [Nat.add_zero] using h.seq_same (fun u _ hp => Runs.skip w u E hp)

theorem trace_run {w : Window} {E : Finset ℕ} {t : Text} {m u : Memory} {k : ℕ}
    {P : Memory → Prop} (h : Build.Trace w E t m u k) (value : P u) : Runs w t m k E P :=
  ⟨u, k, h.steps, le_rfl, value, h.frame, h.writes⟩

theorem trace_then {w : Window} {E : Finset ℕ} {t tail : Text} {m u : Memory} {k j : ℕ}
    {P : Memory → Prop} (h : Build.Trace w E t m u k) (rest : Runs w tail u j E P) :
    Runs w (.seq t tail) m (k+j) E P :=
  (trace_run (P := (· = u)) h rfl).seq_same (fun _ _ eq => eq.symm ▸ rest)

/-- Two instructions form a static address at the head of a flat instruction block. -/
theorem address_then {l : Layout s} {w : Window} {σ : Store s} {m : Memory}
    {E : Finset ℕ} {os : Ops} {k : ℕ} {P : Memory → Prop}
    (fit : l.Fits w) (rep : l.Rep σ m) (a : Slot s) (r : Fin 256) (small : r.val < 200)
    (mem : r.val ∈ E) (top : l.addr a ≤ w.hi)
    (rest : Runs w (block os) (m.update r.val (l.addr a : ℤ)) k E P) :
    Runs w (block (.const r (a.off : ℤ) :: .add r a.port.reg r :: os)) m (2+k) E P := by
  have room : ctl < w.hi := Nat.lt_trans (by decide) fit.room
  have distinct : a.port.reg.val ≠ r.val := by have := a.port.reg_val fit.arity; omega
  have off : a.off ≤ w.hi := (Nat.le_add_left ..).trans top
  have base := (l.addr_ge a).trans top
  let u := m.update r.val (a.off : ℤ)
  have ptr : u a.port.reg.val = (l.base a.port : ℤ) := by
    simp [u, Finsupp.update_apply, distinct, rep.ptr]
  have val : u r.val = (a.off : ℤ) := by simp [u]
  have add := Build.add_run (m := u) r a.port.reg r room mem
    (ptr ▸ address_word base) (val ▸ address_word off)
  rw [ptr, val, ← Nat.cast_add] at add
  unfold u at add
  rw [Finsupp.update_idem] at add
  have cn := Build.const_run (m := m) r (a.off : ℤ) room mem (address_word off)
  simpa only [block, ← Nat.add_assoc, Nat.reduceAdd] using trace_then cn (trace_then add rest)

/-- Only a writable logical slot needs a physical non-aliasing argument. -/
theorem rep_store {l : Layout s} {w : Window} {σ : Store s} {m : Memory}
    (fit : l.Fits w) (rep : l.Rep σ m) {a : Slot s} (valid : l.valid a)
    (wr : a.port.writable) (x : ℤ) : l.Rep (σ.set a x) (m.update (l.addr a) x) := by
  refine ⟨fun p => ?_, fun b hb => ?_⟩
  · have ne : p.reg.val ≠ l.addr a := fun eq => fit.reg_not_mem p (eq ▸ l.addr_mem valid wr)
    simp [Finsupp.update_apply, ne, rep.ptr]
  · by_cases eq : b = a
    · subst b; simp
    · rw [Store.set_other eq]
      simp [Finsupp.update_apply, (fit.addr_ne valid hb wr (Ne.symm eq)).symm, rep.word b hb]

end RSA.RAM.Lib.Matrix.RT
