import ExactCVP.ReleaseOtherRowsTraffic

/-! # Absolute tick of each original-row load and each result store -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open Chunks (Access indirect)
open Edge (Log loopLog)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {P : Program} {t u : State} {L : ℕ}

/-- Tick zero is the first instruction of the fragment. -/
def Occurs (log : Log) (k : ℕ) (a : Access) : Prop := log[k]? = some (some a)

namespace Occurs

variable {l r : Log} {a : Access} {k c : ℕ}

theorem lt (o : Occurs l k a) : k < l.length := by
  by_contra! h
  rw [Occurs, List.getElem?_eq_none h] at o
  cases o

theorem left (o : Occurs l k a) (r : Log) : Occurs (l ++ r) k a := by
  rw [Occurs, List.getElem?_append_left o.lt]
  exact o

theorem right (o : Occurs r k a) (len : l.length = c) : Occurs (l ++ r) (c+k) a := by
  rw [Occurs, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
  exact o

theorem desc {f : Fin n → Log} (i : Fin n) (len : ∀ j, (f j).length = c)
    (o : Occurs (f i) k a) : Occurs (loopLog f n le_rfl) (i.rev.val*(c+3)+1+k) a := by
  have hk := o.lt
  rw [len] at hk
  rw [Occurs, ScoreRAM.loop_tick len hk n le_rfl i.rev,
    show i.rev.rev.castLE (le_refl n) = i from Fin.rev_rev i]
  exact o

theorem placed (ex : Execution W L P t u b C Y h) (o : Occurs (schedule b C Y h) k a) :
    k < ticks v m n ∧ ∀ y ∈ (run P k t).support, indirect y.mem P[y.pc]? = some a := by
  have hk := o.lt
  refine ⟨by rw [← schedule_length b C Y h]; exact hk, ?_⟩
  intro y hy
  rw [ex.trace k hk y hy]
  rw [Occurs, List.getElem?_eq_getElem hk] at o
  exact Option.some.inj o

end Occurs

/-- Offset inside the lift or correction loop. The two loads are at 2
and 4 of the nine body ticks. The signed store is at 8. -/
def passTick {d : ℕ} (j : Fin d) (a : ℕ) := 1+(j.rev.val*(9+3)+1+a)

theorem Pass.access {x y q : ℕ} {a c : Fin n → ℤ} {p : Pass} (j : Fin n)
    {k : ℕ} {e : Access} (o : Occurs (p.columnLog x y q a c j) k e) :
    Occurs (p.schedule x y q a c) (passTick j k) e :=
  (Occurs.desc (f := p.columnLog x y q a c) (c := 9) j (fun _ => rfl) o).right rfl

/-- Offset in the active forward occurrence. -/
def rowTick (m n i k : ℕ) := 4 + (i*(2+rowTicks m n+3)+1+(2+k))

theorem row_access {i : Fin v} {k : ℕ} {e : Access} (o : Occurs (rowLog b C Y h i) k e) :
    Occurs (schedule b C Y h) (rowTick m n i.val k) e := by
  have entry : Occurs (stepLog b C Y h i.rev) (2+k) e := by
    rw [stepLog, Fin.rev_rev]
    exact o.right rfl
  have obs := Occurs.desc i.rev (step_length b C Y h) entry
  rw [Fin.rev_rev] at obs
  exact obs.right rfl

def liftTick (m : ℕ) (i : ℕ) (j : Fin n) (k : ℕ) := rowTick m n i (2+passTick j k)

def correctTick (n : ℕ) (i : ℕ) (j : Fin m) (k : ℕ) :=
  rowTick m n i ((2+Pass.ticks n) + ((2+MatVec.ticks m n) + passTick j k))

def storeTick (n : ℕ) (i : ℕ) (j : Fin m) := correctTick n i j 8

theorem lift_access {i : Fin v} {j : Fin n} {k : ℕ} {e : Access}
    (o : Occurs (Pass.liftRow.columnLog (b.rows+i.val*n) b.shift b.work (Y i) h j) k e) :
    Occurs (schedule b C Y h) (liftTick m i.val j k) e := by
  apply row_access (i := i)
  exact ((Pass.access j o).right (l := [none,none]) rfl).left _

theorem correct_access {i : Fin v} {j : Fin m} {k : ℕ} {e : Access}
    (o : Occurs (Pass.correct.columnLog (b.out+i.val*m) b.second (b.out+i.val*m)
      (C.image (lifted h (Y i))) C.second j) k e) :
    Occurs (schedule b C Y h) (correctTick n i.val j k) e :=
  row_access (i := i) (((Pass.access j o).right (image_length ..)).right (lift_length ..))

/-- A particular supported machine state at a specified tick has this
actual effective indirect address and signed transfer value. -/
def AtTick (P : Program) (t : State) (total k : ℕ) (e : Access) : Prop :=
  k < total ∧ ∀ y ∈ (run P k t).support, indirect y.mem P[y.pc]? = some e

theorem Execution.lift_at (ex : Execution W L P t u b C Y h) (i : Fin v) (j : Fin n) :
    AtTick P t (ticks v m n) (liftTick m i.val j 2) (.read (b.rows+i.val*n+j.val) (Y i j)) ∧
    AtTick P t (ticks v m n) (liftTick m i.val j 4) (.read (b.shift+j.val) (h j)) ∧
    AtTick P t (ticks v m n) (liftTick m i.val j 8) (.write (b.work+j.val) (2*Y i j+h j)) :=
  ⟨Occurs.placed ex (lift_access (i := i) (j := j) rfl),
    Occurs.placed ex (lift_access (i := i) (j := j) rfl),
    Occurs.placed ex (lift_access (i := i) (j := j) rfl)⟩

theorem Execution.correct_at (ex : Execution W L P t u b C Y h) (i : Fin v) (j : Fin m) :
    AtTick P t (ticks v m n) (correctTick n i.val j 2)
      (.read (b.out+i.val*m+j.val) (C.image (lifted h (Y i)) j)) ∧
    AtTick P t (ticks v m n) (correctTick n i.val j 4) (.read (b.second+j.val) (C.second j)) ∧
    AtTick P t (ticks v m n) (storeTick n i.val j) (.write (b.out+i.val*m+j.val) (C.V' h (Y i) j)) :=
  ⟨Occurs.placed ex (correct_access (i := i) (j := j) rfl),
    Occurs.placed ex (correct_access (i := i) (j := j) rfl),
    Occurs.placed ex (correct_access (i := i) (j := j) rfl)⟩

theorem store_order {i k : Fin v} (before : i.val < k.val) (j l : Fin m) (n : ℕ) :
    storeTick n i.val j < storeTick n k.val l := by
  have h := Nat.mul_le_mul_right (2+rowTicks m n+3) before
  rw [Nat.succ_mul] at h
  unfold storeTick correctTick rowTick passTick
  unfold rowTicks Pass.ticks at *
  have := j.rev.isLt
  omega

#print axioms Execution.lift_at
#print axioms Execution.correct_at
#print axioms store_order

end CVPRelease.OtherRows
