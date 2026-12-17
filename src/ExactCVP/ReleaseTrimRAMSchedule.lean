import ExactCVP.ReleaseTrimRAMStores

/-! Zero-based times of individual indirect instructions. These formulas
include the guard and every transfer in the caller's actual execution. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

def scanTick (c : Params) (u i offset : ℕ) :=
  minTicks u + (powerTicks c + (4 + (i*(12+3)+1+offset)))

def copyTick (c : Params) (f : Fin u → ℤ) (i offset : ℕ) :=
  filterTicks c f + (2 + (i*(13+3)+1+offset))

theorem scan_slot (c : Params) (src dst : ℕ) (f : Fin u → ℤ) (Z : IntTable u n)
    (i : Fin u) (a : ℕ) (lt : a < 12) :
    (trimLog c src dst f Z)[scanTick c u i.val a]? = (roundLog c f i)[a]? := by
  have inScan : 4 + (i.val*(12+3)+1+a) < scanTicks u := by unfold scanTicks; omega
  have inIndex : scanTick c u i.val a < filterTicks c f := by
    unfold scanTick filterTicks indexTicks
    omega
  rw [trimLog, List.getElem?_append_left (by rw [indexLog_length]; exact inIndex),
    indexLog, scanTick, List.getElem?_append_right (by rw [minimumLog_length]; omega),
    minimumLog_length, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [scanLog_length]; exact inScan), scanLog,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  have tick := ScoreRAM.loop_tick (f := fun j : Fin u => roundLog c f j.rev)
    (fun _ => rfl) lt u le_rfl i
  have eq : (i.rev.castLE (le_refl u)).rev = i := Fin.rev_rev i
  rw [eq] at tick
  exact tick

theorem copy_slot (c : Params) (src dst : ℕ) (f : Fin u → ℤ) (Z : IntTable u n)
    (i : Fin ((selected c f).length*n)) (a : ℕ) (lt : a < 13) :
    (trimLog c src dst f Z)[copyTick c f i.val a]? = (wordLog c src dst Z (selected c f) i)[a]? := by
  rw [trimLog, copyTick, List.getElem?_append_right (by rw [indexLog_length]; omega),
    indexLog_length, Nat.add_sub_cancel_left, gatherLog, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  have tick := ScoreRAM.loop_tick (f := fun j : Fin ((selected c f).length*n) =>
      wordLog c src dst Z (selected c f) j.rev) (fun _ => rfl) lt _ le_rfl i
  have eq : (i.rev.castLE (le_refl _)).rev = i := Fin.rev_rev i
  rw [eq] at tick
  exact tick

variable {P : Program} {x : State}

def AtTick (P : Program) (x : State) (k : ℕ) (event : Option Access) : Prop :=
  ∀ y ∈ (run P k x).support, indirect y.mem P[y.pc]? = event

theorem at_tick {log : Log} {event : Option Access} (follows : Follows P x log)
    (eq : log[k]? = some event) : AtTick P x k event := by
  obtain ⟨lt, slot⟩ := List.getElem?_eq_some_iff.mp eq
  exact fun y hy => (follows _ lt y hy).trans slot

/-- There is precisely one second-pass load for each occurrence and a store
at its rank among successful predecessors exactly when it passes the test. -/
theorem scan_events (follows : Follows P x (trimLog c src dst f Z)) (i : Fin u) :
    AtTick P x (scanTick c u i.val 2) (some (.read (c.scores+i.val) (f i))) ∧
    AtTick P x (scanTick c u i.val 10) (idEvent c f i) := by
  constructor
  · apply at_tick follows
    rw [scan_slot _ _ _ _ _ _ _ (by decide)]
    rfl
  · apply at_tick follows
    rw [scan_slot _ _ _ _ _ _ _ (by decide)]
    rfl

/-- A returned cell reads its own original coefficient after the ID
lookup. Consecutive payload stores are separated by exactly 16 ticks. -/
theorem copy_events (follows : Follows P x (trimLog c src dst f Z))
    (i : Fin ((selected c f).length*n)) :
    AtTick P x (copyTick c f i.val 5)
      (some (.read (c.ids+i.divNat.val) (((selected c f).get i.divNat).val : ℤ))) ∧
    AtTick P x (copyTick c f i.val 9)
      (some (.read (src+((selected c f).get i.divNat).val*n+i.modNat.val)
        (payload Z (selected c f) i))) ∧
    AtTick P x (copyTick c f i.val 12)
      (some (.write (dst+i.val) (payload Z (selected c f) i))) := by
  refine ⟨at_tick follows ?_, at_tick follows ?_, at_tick follows ?_⟩ <;>
    rw [copy_slot _ _ _ _ _ _ _ (by decide)] <;> rfl

#print axioms scan_events
#print axioms copy_events
end CVPRelease.TrimRAM
