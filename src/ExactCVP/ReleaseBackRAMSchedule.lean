import ExactCVP.ReleaseBackRAMCost

/-! # Every store in the caller, including the full clearing prefix -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Edge (Observed Log loopLog)
open ScoreRAM (stores stores_append loop_stores no_loop_stores loop_tick)
open Chunks (indirect)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute


variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ}
  {A : Table n} {b o v : Vec n}

theorem clearLog_length (p : Ports) (n : ℕ) : (clearLog p n).length = clearTicks n := by
  rw [clearLog, List.length_append, Edge.loopLog_length (ticks := 3) (fun _ => rfl)]
  rfl

theorem updateLog_length (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) (j : Fin k) :
    (updateLog p A b o hk j).length = rowTicks n := rowLog_length ..

theorem backLog_length (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) :
    (backLog p A b o hk).length = backTicks n k := by
  rw [backLog, List.length_append, clearLog_length, reverseLog, List.length_append,
      Edge.loopLog_length (updateLog_length p A b o hk)]
  rfl

theorem row_store (p : Ports) (A : Table n) (b o v : Vec n) (i : Fin n) (a : ℤ) :
    stores (rowLog p A b o v i a) = [(p.out+i.val, a)] := by
  rw [rowLog, stores_append, stores_append, valueLog, stores_append, stores_append,
    ScoreRAM.dotLog, stores_append, no_loop_stores (fun _ => rfl)]
  cases flag : p.shifted <;>
    simp only [shiftLog, flag] <;> rfl

/-- In order of execution, the only indirect writes are n physical zeros
followed by the k final values. Both lists are in descending address order. -/
theorem back_order (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) :
    stores (backLog p A b o hk) =
      List.ofFn (fun j : Fin n => (p.out+j.rev.val, (0 : ℤ))) ++
      List.ofFn (fun j : Fin k =>
        (p.out+j.rev.val, Backsolve.solve A b o k (j.rev.castLE hk))) := by
  rw [backLog, stores_append, clearLog, stores_append, reverseLog, stores_append,
    loop_stores (fun i : Fin n => (p.out+i.val, 0)) (fun _ => rfl),
    loop_stores (f := updateLog p A b o hk)
      (fun j : Fin k => (p.out+j.val, Backsolve.solve A b o k (j.castLE hk)))
      (fun _ => row_store ..)]
  rfl

/-- Zero-based tick of the store on clearing iteration j. -/
def clearTick (j : ℕ) := 5 + (j*(3+3)+1+2)

/-- Zero-based tick of the store on solving iteration j. -/
def updateTick (n j : ℕ) :=
  clearTicks n + (1 + (j*(rowTicks n+3)+1+(3+valueTicks n+1)))

theorem clear_slot (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) (j : Fin n) :
    (backLog p A b o hk)[clearTick j.val]? = some (some (.write (p.out+j.rev.val) 0)) := by
  have lt : clearTick j.val < (clearLog p n).length := by
    rw [clearLog_length, clearTicks, clearTick]
    omega
  rw [backLog, List.getElem?_append_left lt, clearLog, clearTick,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [loop_tick (c := 3) (fun _ => rfl) (by decide : 2 < 3) n le_rfl j]
  rfl

theorem update_slot (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) (j : Fin k) :
    (backLog p A b o hk)[updateTick n j.val]? =
      some (some (.write (p.out+j.rev.val) (Backsolve.solve A b o k (j.rev.castLE hk)))) := by
  rw [backLog, updateTick, List.getElem?_append_right (by rw [clearLog_length]; omega),
    clearLog_length, Nat.add_sub_cancel_left, reverseLog, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [loop_tick (updateLog_length p A b o hk)
    (by unfold rowTicks; omega : 3+valueTicks n+1 < rowTicks n) k le_rfl j]
  unfold updateLog rowLog
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_right (by rw [valueLog_length]; omega),
    valueLog_length, Nat.add_sub_cancel_left]
  rfl

theorem observed_at {t : Text} {log : Log} {r : ℕ} {a : Option Chunks.Access}
    (obs : Observed t s log) (slot : log[r]? = some a)
    {P : Code} {x : MachineState} (mem : x.mem = s) (live : x.halted = false)
    (code : At P x.pc (fragment ctl (lowered t) x.pc)) :
    r < log.length ∧ ∀ u ∈ (execute P r x).support, indirect u.mem P[u.pc]? = a := by
  have lt : r < log.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at slot
    contradiction
  rw [List.getElem?_eq_getElem lt] at slot
  exact ⟨lt, fun u hu => (obs P x mem live code r lt u hu).trans (Option.some.inj slot)⟩

/-- The actual surrounding program fetches each advertised store at
the specified tick. This also witnesses the stores of zero to the suffix. -/
theorem stores_at {P : Code} {x : MachineState}
    (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o x.mem)
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width)
    (live : x.halted = false) (code : At P x.pc (backProgram x.pc)) :
    (∀ j : Fin n, clearTick j.val < backTicks n k ∧
      ∀ u ∈ (execute P (clearTick j.val) x).support,
        indirect u.mem P[u.pc]? = some (.write (p.out+j.rev.val) 0)) ∧
    (∀ j : Fin k, updateTick n j.val < backTicks n k ∧
      ∀ u ∈ (execute P (updateTick n j.val) x).support,
        indirect u.mem P[u.pc]? =
          some (.write (p.out+j.rev.val) (Backsolve.solve A b o k (j.rev.castLE hk)))) := by
  obtain ⟨_, path, _⟩ := back_exact l hk h small wide
  rw [← path.length]
  exact ⟨fun j => observed_at path.accesses (clear_slot p A b o hk j) rfl live code,
    fun j => observed_at path.accesses (update_slot p A b o hk j) rfl live code⟩

#print axioms back_order
#print axioms stores_at

end CVPRelease.BackRAM
