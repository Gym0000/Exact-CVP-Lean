import ExactCVP.ReleaseCleanJointRead

/-! # Effective addresses and values of the score transfers -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

open Represent (Phase phase_run phase_exact)
open Chunks (Follows)

variable {W : Window} {B : Bases} {c : Params} {m n u k w dst L i d : ℕ}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {s y z : CPU} {P : Prog}

open TrimRAM (AtTick at_tick firstTick scanTick idEvent)
open DistinctRows (gatherLog visitLog visitLog_length pickLog rowLog)
open PackRows (forward)

theorem gather_slot (src stream dest : ℕ) (Y : IntTable u 1) (is : List (Fin u))
    (j : Fin is.length) (a : ℕ) (ha : a < 20) :
    (gatherLog src stream dest Y is)[j.val*23+1+a+2]? =
      (pickLog stream is j ++ (List.replicate 5 none ++
        rowLog (src+(is.get j).val) (dest+j.val) (Y (is.get j))))[a]? := by
  have tick := ScoreRAM.loop_tick (c := 20) (visitLog_length src stream dest Y is)
    ha is.length le_rfl j
  have rev : forward (j.rev.castLE (le_refl is.length)) = j := by
    apply Fin.ext
    simp [forward, Fin.rev]
    omega
  rw [gatherLog, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
  rw [show 23 = 20+3 by decide, tick, visitLog]
  simp only [rev, Nat.mul_one]

/-- In each 23-tick iteration the actual indirect instructions are the
ID lookup, the corresponding score read and the store at the current rank. -/
theorem gather_events (log : Follows P s (scoreLog B c X V xs))
    (j : Fin (ids X V xs).length) :
    let i := (ids X V xs).get j
    let value := ScoreRAM.score X V (xs.get i)
    AtTick P s (j.val*23+5) (some (.read (B.work.out+j.val) (i.val : ℤ))) ∧
    AtTick P s (j.val*23+13) (some (.read (B.work.scores+i.val) value)) ∧
    AtTick P s (j.val*23+14) (some (.write (c.scores+j.val) value)) := by
  have slot := gather_slot B.work.scores B.work.out c.scores (column X V xs) (ids X V xs) j
  refine ⟨at_tick log ?_, at_tick log ?_, at_tick log ?_⟩
  · exact (slot (a := 2) (by decide)).trans rfl
  · exact (slot (a := 10) (by decide)).trans (by simp [rowLog, Edge.loopLog,
      DistinctRows.moveLog, pickLog, column, forward, List.replicate_succ])
  · exact (slot (a := 11) (by decide)).trans (by simp [rowLog, Edge.loopLog,
      DistinctRows.moveLog, pickLog, column, forward, List.replicate_succ])

/-- Both trim passes read the value placed at the compact address by
the preceding gather. Their tick origins are the two actual subroutine
entries, at offsets 201 and 237 within the same placed execution. -/
theorem Placed.events (h : Placed W L B c dst A t X V xs P s z k) :
    let ys := representatives A t xs
    let f := values X V ys
    ∃ g r, g.pc = s.pc+201 ∧ r.pc = s.pc+237 ∧
      (∃ j ≤ k, execute P j s = PMF.pure g) ∧
      (∃ j ≤ k, execute P j s = PMF.pure r) ∧
      ∀ j : Fin ys.length, ∃ i : Fin xs.length,
        xs.get i = ys.get j ∧
        AtTick P g (j.val*23+5) (some (.read (B.work.out+j.val) (i.val : ℤ))) ∧
        AtTick P g (j.val*23+13) (some (.read (B.work.scores+i.val) (f j))) ∧
        AtTick P g (j.val*23+14) (some (.write (c.scores+j.val) (f j))) ∧
        AtTick P r (firstTick j.val) (some (.read (c.scores+j.val) (f j))) ∧
        AtTick P r (scanTick c ys.length j.val 2) (some (.read (c.scores+j.val) (f j))) ∧
        AtTick P r (scanTick c ys.length j.val 10) (idEvent c f j) := by
  obtain ⟨a, b, i, total, initial, first, gather, finish⟩ := h.parts
  obtain ⟨g, setup, _, log, _⟩ := gather.parts
  obtain ⟨r, link, _, _, trim, _⟩ := finish.parts
  have pc₀ : a.pc = s.pc+195 := initial.path.pc
  have pc₁ : g.pc = a.pc+6 := setup.path.pc
  have pc₂ : b.pc = a.pc+32 := gather.phase.path.pc
  have pc₃ : r.pc = b.pc+10 := link.path.pc
  unfold gatherTicks finishTicks at total
  refine ⟨g, r, by omega, by omega, ⟨i+6, by omega, (initial.path.span.join setup.path.span).run⟩,
    ⟨i+gatherTicks (ids X V xs).length+10, by unfold gatherTicks; omega,
      ((initial.path.span.join gather.phase.path.span).join link.path.span).run⟩, ?_⟩
  intro j
  have len := first.result.output.count.symm.trans first.result.count
  rw [Int.natCast_inj] at len
  let rank : Fin (ids X V xs).length := ⟨j.val, j.isLt.trans_le len.ge⟩
  let index := (ids X V xs).get rank
  have same : xs.get index = (representatives A t xs).get j := by
    have lt : rank.val < ((ids X V xs).map xs.get).length := by
      rw [List.length_map]; exact rank.isLt
    funext d
    have eq := first.result.output.dense.table ⟨rank.val, lt⟩ d
    simp only [List.get_eq_getElem, List.getElem_map] at eq
    exact eq.symm.trans (first.result.rows.table j d)
  obtain ⟨id, load, store⟩ := gather_events log rank
  rw [show xs.get ((ids X V xs).get rank) = _ from same] at load store
  exact ⟨index, same, id, load, store, TrimRAM.first_event trim j, TrimRAM.scan_events trim j⟩

#print axioms gather_slot
#print axioms gather_events
#print axioms Placed.events

end CVPRelease.CleanJoint
