import ExactCVP.ReleasePivotReturn

/-!
# Composing physical write certificates

Each witness below is a trace of the real placed text for every sufficiently
large auxiliary bound. No memory is added, initialized or changed by varying
the bound. Clock uniqueness transfers the write prefix to the original
charged execution, with its original window, time and operand bounds.
-/

namespace CVPRelease.Pivot

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Filter

/-- A parameter used only to separate the address proof from the cost proof. -/
def boundWindow (b : ℕ) : Window := ⟨258, b + 258, b, by decide⟩

/-- Every write, including writes later undone, lies in `E`. -/
def WritesOnly (E : Finset ℕ) (t : Text) (m u : Memory) : Prop :=
  ∃ k, ∀ᶠ b in atTop, Build.Trace (boundWindow b) E t m u k

namespace WritesOnly

variable {E F : Finset ℕ} {m u v : Memory} {t a b : Text} {r : Fin 256}

theorem prefixIn {w : Window} {k : ℕ} (h : WritesOnly E t m u)
    (p : Steps w t m v k) : PrefixIn t m k E := by
  obtain ⟨_,ht⟩ := h
  obtain ⟨_,tr⟩ := ht.exists
  rw [(steps_unique p tr.steps).1]
  exact tr.writes

theorem frame (h : WritesOnly E t m u) : SameOutside E m u := by
  obtain ⟨_,ht⟩ := h
  obtain ⟨_,tr⟩ := ht.exists
  exact tr.frame

theorem mono (h : WritesOnly E t m u) (incl : E ⊆ F) : WritesOnly F t m u := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, hk.mono fun _ tr => tr.mono incl⟩

theorem seq (h : WritesOnly E a m u) (g : WritesOnly E b u v) :
    WritesOnly E (.seq a b) m v := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact ⟨i+j, (hi.and hj).mono fun _ h => h.1.seq h.2⟩

theorem skip (E : Finset ℕ) (m : Memory) : WritesOnly E .skip m m :=
  ⟨0, Eventually.of_forall fun _ => Build.Trace.skip _ _ _⟩

private theorem room (b : ℕ) : ctl < (boundWindow b).hi := by
  change 256 < b + 258
  omega

private theorem width {b n : ℕ} (h : n ≤ b) : n ≤ ((boundWindow b).env 0).width := by
  simp only [boundWindow, Window.env]
  omega

private theorem safe (op : Op) (m : Memory) :
    ∀ᶠ b in atTop, safeOp (boundWindow b) m op := by
  filter_upwards [eventually_ge_atTop ((memoryAddresses m op.instruction).toFinset.sup id),
    eventually_ge_atTop ((operands m op.instruction).toFinset.sup bits)] with b ha hv
  constructor
  · intro i hi
    have h : i ≤ b := (Finset.le_sup (f := id) (List.mem_toFinset.mpr hi)).trans ha
    change i < b + 258
    omega
  · intro z hz
    exact width ((Finset.le_sup (f := bits) (List.mem_toFinset.mpr hz)).trans hv)

theorem block (ops : Ops) (det : ∀ op ∈ ops, ∀ d, op.lower bank 0 ≠ .fairBit d)
    (wr : writesIn E ops m) : WritesOnly E (LinftySVP.Layered.block ops) m (evalBlock ops m) := by
  induction ops generalizing m with
  | nil => exact skip _ _
  | cons op ops ih =>
    have head : WritesOnly E (.atom op) m ((op.lower bank 0).eval m false) :=
      ⟨1, (safe _ _).mono fun _ h =>
        Build.Trace.atom op (det op (List.mem_cons_self ..)) h wr.1⟩
    exact head.seq (ih (fun x hx => det x (List.mem_cons_of_mem _ hx)) wr.2)

theorem ifPos (on : 0 < m r.val) (yes : WritesOnly E a m u) :
    WritesOnly E (.ifPos r a b) m u := by
  obtain ⟨k,h⟩ := yes
  refine ⟨1+k, ?_⟩
  filter_upwards [h, eventually_ge_atTop (bits (m r.val))] with l hl hw
  exact Build.Trace.ifPos on (room l) (width hw) hl

theorem ifNonpos (off : ¬0 < m r.val) (ctrl : ctl ∈ E) (no : WritesOnly E b m u) :
    WritesOnly E (.ifPos r a b) m (u.update ctl 1) := by
  obtain ⟨k,h⟩ := no
  refine ⟨1+k+2, ?_⟩
  filter_upwards [h, eventually_ge_atTop (bits (m r.val))] with l hl hw
  exact Build.Trace.ifNonpos off (room l) (width hw) ctrl hl

theorem whileDone (off : ¬0 < m r.val) (ctrl : ctl ∈ E) :
    WritesOnly E (.whilePos r t) m (m.update ctl 1) := by
  refine ⟨3, ?_⟩
  filter_upwards [eventually_ge_atTop (bits (m r.val))] with l hw
  exact ⟨Steps.whileDone off (room l) (width hw), (SameOutside.refl _ _).update ctrl 1,
    prefixIn_whileDone off ctrl⟩

theorem whileMore (on : 0 < m r.val) (ctrl : ctl ∈ E)
    (step : WritesOnly E t m u) (rest : WritesOnly E (.whilePos r t) (u.update ctl 1) v) :
    WritesOnly E (.whilePos r t) m v := by
  obtain ⟨i,hi⟩ := step
  obtain ⟨j,hj⟩ := rest
  refine ⟨1+i+2+j, ?_⟩
  filter_upwards [hi, hj, eventually_ge_atTop (bits (m r.val))] with l hf hg hw
  exact ⟨Steps.whileMore on (room l) (width hw) hf.steps hg.steps,
    (hf.frame.update ctrl 1).trans hg.frame, prefixIn_whileMore on ctrl hf.steps hf.writes hg.writes⟩

theorem countdown (I : ℕ → Memory → Prop) (ctrl : ctl ∈ E)
    (guard : ∀ {j s}, I j s → s r.val = (j : ℤ))
    (stable : ∀ {j s}, I j s → I j (s.update ctl 1))
    (step : ∀ {j s}, I (j+1) s → ∃ v, WritesOnly E t s v ∧ I j v)
    {n : ℕ} (init : I n m) : ∃ v, WritesOnly E (.whilePos r t) m v ∧ I 0 v := by
  induction n generalizing m with
  | zero =>
    exact ⟨_, whileDone (by rw [guard init]; decide) ctrl, stable init⟩
  | succ n ih =>
    obtain ⟨u, hu, gu⟩ := step init
    obtain ⟨v, hv, gv⟩ := ih (stable gu)
    exact ⟨v, whileMore (by rw [guard init]; positivity) ctrl hu hv, gv⟩

end WritesOnly

#print axioms boundWindow
#print axioms WritesOnly.prefixIn
#print axioms WritesOnly.block
#print axioms WritesOnly.countdown

end CVPRelease.Pivot
