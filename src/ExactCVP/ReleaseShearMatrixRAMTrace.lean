import ExactCVP.ReleaseShearMatrixRAMControl

/-! # Exact instruction and indirect memory traces -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

/-- A trace includes direct instructions and transfers as empty observations. -/
structure Trace (W : Window) (t : Text) (s u : Memory) (k : ℕ) (E : Finset ℕ) (l : Log) (rounds : ℕ := 0) : Prop
    extends ExactRun W t s u k E where
  length : l.length = k
  observed : Observed t s l
  controls : Controls t s k rounds

namespace Trace

variable {W : Window} {s u v : Memory} {k j : ℕ} {E F : Finset ℕ} {t b : Text} {l q : Log}
variable {c d : ℕ}

theorem enlarge (tr : Trace W t s u k E l c) (sub : E ⊆ F) : Trace W t s u k F l c :=
  ⟨tr.toExactRun.enlarge sub, tr.length, tr.observed, tr.controls⟩

theorem seq (x : Trace W t s u k E l c) (y : Trace W b u v j E q d) :
    Trace W (.seq t b) s v (k+j) E (l++q) (c+d) :=
  ⟨x.toExactRun.seq y.toExactRun, by rw [List.length_append, x.length, y.length],
    x.observed.seq x.toExactRun x.length y.observed,x.controls.seq x.steps y.controls⟩

theorem ofOps (ops : Ops) (safe : safeBlock W ops s) (wr : writesIn E ops s)
    (log : blockLog ops s = l) : Trace W (block ops) s (evalBlock ops s) ops.length E l := by
  refine ⟨ExactRun.ofBlock ops safe wr, ?_, Observed.ops ops ?_ log, Controls.ofOps ops safe⟩
  · subst l
    clear wr safe
    induction ops generalizing s with
    | nil => rfl
    | cons op os ih => simp only [blockLog, List.length_cons, ih]
  · subst l
    clear wr
    induction ops generalizing s with
    | nil => simp
    | cons op os ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact safe.1
      · exact ih safe.2.2 x hx

/-- Count a register loop even when the exponent is larger than the entire
address space. Only the guard's word size matters. -/
theorem countdown {r : Fin 256} {n : ℕ} {I : ℕ → Memory → Prop} {f : Fin n → Log}
    (room : ctl < W.hi) (ctrl : ctl ∈ E)
    (width : ∀ i ≤ n, bits (i : ℤ) ≤ (W.env 0).width)
    (len : ∀ i, (f i).length = k)
    (counter : ∀ i s, I i s → s r.val = (i : ℤ))
    (stable : ∀ i s, I i s → I i (s.update ctl 1))
    (step : ∀ (i : Fin n) s, I (i.val+1) s → ∃ z, Trace W b s z k E (f i) ∧ I i.val z)
    (start : I n s) :
    ∃ z, Trace W (.whilePos r b) s z (n*(k+3)+3) E (Edge.loopLog f n le_rfl) (n+1) ∧ I 0 z := by
  have obs := Observed.countdown (W := W) (E := E) (b := b) len counter stable
    (by
      intro i v hi hv
      obtain ⟨z,tr,inv⟩ := step ⟨i,hi⟩ v hv
      exact ⟨z,tr.toExactRun,inv⟩)
    (fun i v hv => (step i v hv).choose_spec.1.observed) start
  suffices loop : ∀ a ≤ n, ∀ v, I a v →
      ∃ z, ExactRun W (.whilePos r b) v z (a*(k+3)+3) E ∧ Controls (.whilePos r b) v (a*(k+3)+3) (a+1) ∧ I 0 z by
    obtain ⟨z,tr,ctrls,inv⟩ := loop n le_rfl s start
    exact ⟨z,⟨tr, Edge.loopLog_length len n le_rfl, obs, ctrls⟩, inv⟩
  intro a
  induction a with
  | zero =>
    intro _ v inv
    have guard : v r.val = 0 := by simpa using counter _ _ inv
    have off : ¬0 < v r.val := by omega
    have wd : bits (v r.val) ≤ (W.env 0).width := by rw [guard]; exact Nat.zero_le _
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_,⟨Steps.whileDone off room wd, (SameOutside.refl E v).update ctrl 1,
      prefixIn_whileDone off ctrl⟩,Controls.done off,stable 0 v inv⟩
  | succ a ih =>
    intro ha v inv
    have eq := counter _ _ inv
    have on : 0 < v r.val := by omega
    have wd : bits (v r.val) ≤ (W.env 0).width := eq ▸ width _ ha
    obtain ⟨u,first,next⟩ := step ⟨a,ha⟩ v inv
    obtain ⟨z,rest,ctls,done⟩ := ih (Nat.le_of_succ_le ha) _ (stable _ u next)
    rw [show (a+1)*(k+3)+3 = 1+k+2+(a*(k+3)+3) by rw [Nat.succ_mul]; omega]
    exact ⟨z,⟨Steps.whileMore on room wd first.steps rest.steps,
      (first.frame.update ctrl 1).trans rest.frame,
      prefixIn_whileMore on ctrl first.steps first.writes rest.writes⟩,
      Controls.more on first.steps first.controls ctls,done⟩

end Trace

def idle (n : ℕ) : Log := List.replicate n none

def isStore : Option Access → Bool
  | some (.write ..) => true
  | _ => false

def isLoad : Option Access → Bool
  | some (.read ..) => true
  | _ => false

theorem count_idle {test : Option Access → Bool} (h : test none = false) (n : ℕ) :
    (idle n).countP test = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold idle at *; simp [List.replicate_succ, h, ih]

theorem count_loop {test : Option Access → Bool} (h : test none = false)
    {n c : ℕ} {f : Fin n → Log} (each : ∀ i, (f i).countP test = c)
    (j : ℕ) (hj : j ≤ n) : (Edge.loopLog f j hj).countP test = j*c := by
  induction j with
  | zero => simp [Edge.loopLog, h]
  | succ j ih =>
    rw [Edge.loopLog, List.countP_append, List.countP_append, List.countP_append,
      ih, each, Nat.succ_mul]
    simp [h, Nat.add_comm]


end CVPRelease.ShearMatrixRAM

