import ExactCVP.ReleaseTrimRAMSpace

/-! Direct access to the position of each score read in both passes. -/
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

/-- ID zero is loaded by the initializer. All further loads occur at a
fixed offset within the minimum loop. -/
def firstTick (i : ℕ) := if i = 0 then 3 else 1+(4+((i-1)*(8+3)+1+2))

theorem first_slot (c : Params) (f : Fin u → ℤ) (i : Fin u) :
    (minimumLog c f)[firstTick i.val]? = some (some (.read (c.scores+i.val) (f i))) := by
  have pos : 0 < u := Nat.zero_lt_of_lt i.isLt
  rw [minimumLog, dite_eq_left pos, firstTick]
  split
  next zero =>
    have eq : i = ⟨0,pos⟩ := Fin.ext zero
    subst i
    rfl
  next nonzero =>
    let j : Fin (u-1) := ⟨i.val-1, by omega⟩
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
    have tick := ScoreRAM.loop_tick (f := compareLog c f) (c := 8)
      (fun _ => rfl) (a := 2) (by decide) (u-1) le_rfl j
    have idx : nextMin (j.rev.castLE (le_refl (u-1))) = i := by
      apply Fin.ext
      simp [nextMin, Fin.rev, j]
      omega
    change (loopLog (compareLog c f) (u-1) le_rfl)[j.val*(8+3)+1+2]? = _
    rw [tick, compareLog, idx]
    rfl

theorem first_event {P : Program} {x : State} (log : Follows P x (trimLog c src dst f Z))
    (i : Fin u) : AtTick P x (firstTick i.val) (some (.read (c.scores+i.val) (f i))) := by
  have slot := first_slot c f i
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  apply at_tick log
  rw [trimLog, List.getElem?_append_left (by rw [indexLog, List.length_append]; omega),
    indexLog, List.getElem?_append_left lt, slot]

/-- For each occurrence the two chronological passes load precisely its
entry word, even if other occurrences have identical rows or scores. -/
theorem Certificate.score_reads {p : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {margin : ℚ}
    {xs : List (Spec.Coeff n)} {g : Fin xs.length → ℤ}
    (cert : Certificate c src dst w A t margin xs g s y) (input : Input c g s)
    {P : Program} {x : State} (mem : x.mem = s) (live : x.halted = false)
    (code : At P x.pc (trimProgram x.pc)) (i : Fin xs.length) :
    let event := some (Access.read (c.scores+i.val) (s (c.scores+i.val)))
    AtTick P x (firstTick i.val) event ∧
    AtTick P x (scanTick c xs.length i.val 2) event ∧
    AtTick P x (scanTick c xs.length i.val 10) (idEvent c g i) := by
  have log := cert.accesses P x mem live code
  rw [input.resident.data i]
  exact ⟨first_event log i, scan_events log i⟩

#print axioms Certificate.score_reads
end CVPRelease.TrimRAM
