import ExactCVP.ReleaseParityKeysCost

/-! # The actual load and store ticks of each occurrence -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open Chunks (Access Follows indirect)

variable {W : Window} {B : Bases} {n p u out L k : ℕ} {xs : List (Spec.Coeff n)}
    {score : Fin xs.length → ℤ} {P : Prog} {s z : CPU}

/-- Zero-based tick of instruction a in the body for original occurrence i. -/
def bodyTick (n : ℕ) (i : Fin u) (a : ℕ) := 2 + (i.rev.val*(bodyTicks n+3)+1+a)

def storeTick (n : ℕ) (i : Fin u) := bodyTick n i (3+(rowTicks n+1))

def loadTick (i : Fin u) (j : Fin n) := bodyTick n i (3+(3+(j.rev.val*(7+3)+1+2)))

theorem body_slot (i : Fin xs.length) {a : ℕ} (ha : a < bodyTicks n) :
    (packLog p out xs)[bodyTick n i a]? = (bodyLog p out xs i)[a]? := by
  rw [packLog, bodyTick, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [ScoreRAM.loop_tick (bodyLog_length p out xs) ha]
  have eq : i.rev.rev.castLE (le_refl xs.length) = i := Fin.rev_rev i
  rw [eq]

theorem store_slot (i : Fin xs.length) :
    (packLog p out xs)[storeTick n i]? =
      some (some (.write (out+i.val) (key (xs.get i)))) := by
  rw [storeTick, body_slot i (by unfold bodyTicks; omega), bodyLog,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (by rw [rowLog_length]; omega), rowLog_length]
  simp

theorem load_slot (i : Fin xs.length) (j : Fin n) :
    (packLog p out xs)[loadTick i j]? =
      some (some (.read (p+i.val*n+j.val) (xs.get i j))) := by
  have hj := j.rev.isLt
  have ht : 3+(j.rev.val*(7+3)+1+2) < rowTicks n := by unfold rowTicks; omega
  rw [loadTick, body_slot i (by unfold bodyTicks; omega), bodyLog,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [rowLog_length]; exact ht), rowLog,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [ScoreRAM.loop_tick (f := digitLog (p+i.val*n) (xs.get i)) (c := 7)
    (fun _ => rfl) (a := 2) (by decide)]
  have eq : j.rev.rev.castLE (le_refl n) = j := Fin.rev_rev j
  rw [eq]
  rfl

theorem observe_slot {l : Log} {a : Access} {j : ℕ} (tr : Follows P s l)
    (read : l[j]? = some (some a)) :
    j < l.length ∧ ∀ y ∈ (execute P j s).support, indirect y.mem P[y.pc]? = some a := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨lt, fun y hy => (tr j lt y hy).trans eq⟩

/-- Even within the combined program, these are observations of the
instruction fetched from the caller's own program at the stated tick. -/
theorem Placed.load_at (r : Placed W p B xs score L P s z k) (i : Fin xs.length) (j : Fin n) :
    loadTick i j < packTicks xs.length n ∧
    ∀ y ∈ (execute P (loadTick i j) s).support,
      indirect y.mem P[y.pc]? = some (.read (p+i.val*n+j.val) (xs.get i j)) := by
  rw [← packLog_length p B.keys xs]
  exact observe_slot r.trace (load_slot i j)

theorem Placed.store_at (r : Placed W p B xs score L P s z k) (i : Fin xs.length) :
    storeTick n i < packTicks xs.length n ∧
    ∀ y ∈ (execute P (storeTick n i) s).support,
      indirect y.mem P[y.pc]? = some (.write (B.keys+i.val) (key (xs.get i))) := by
  rw [← packLog_length p B.keys xs]
  exact observe_slot r.trace (store_slot i)

#print axioms body_slot
#print axioms observe_slot
#print axioms load_slot
#print axioms store_slot
#print axioms Placed.load_at
#print axioms Placed.store_at

end CVPRelease.ParityKeys
