import ExactCVP.ReleaseParityRowsLoop

/-! # At every placement, the ordered read and write trace and the paid return -/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open Edge (Observed Log loopLog RegionFits tableView)
open Chunks (indirect blockLog Access Follows)
open LabelMaterial (Returned)

variable {u n b xp w H L : ℕ} {W : Window} {s : Memory} {X : IntTable u n}
  {P : Program} {t : State}

def cellLog (b xp : ℕ) (X : IntTable u n) (i : Fin (u*n)) : Log :=
  let x := X i.divNat i.modNat
  [none, none, some (.read (b+i.val) x), none, none, none,
   some (.write (xp+i.val) (x%2+1))]

def accessLog (b xp : ℕ) (X : IntTable u n) : Log :=
  [none, none, none] ++ loopLog (cellLog b xp X) (u*n) le_rfl

theorem log_length (b xp : ℕ) (X : IntTable u n) :
    (accessLog b xp X).length = ticks u n := by
  rw [accessLog, List.length_append, Edge.loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

theorem cell_observed (l : Layout W b xp u n) (i : Fin (u*n))
    (v : Filling b xp X (i.val+1) s) : Observed (block cellOps) s (cellLog b xp X i) := by
  apply Observed.ops _ (by simp [cellOps, Named.Op.lower])
  have hs := (l.src.slot i).1
  have nb : b+i.val ≠ 20 := by omega
  have ns : b+i.val ≠ 23 := by omega
  have word := Edge.tableAt_iff_flat.mp v.entry.data i
  simp [cellOps, cellLog, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    LinftySVP.Algorithm.Structured.Op.eval, indirect,
    Finsupp.update_apply, v.cursor.left, v.cursor.one, v.cursor.two, v.entry.source,
    v.entry.dest, B.HashRAM.indexNat, nb, ns, word]

/-- An observation for every executed tick, including every control transfer. -/
theorem accesses (l : Layout W b xp u n) (d : Entry b xp X s)
    (fit : FitsTable w X) (wide : width u n w ≤ (W.env 0).width) :
    Observed parityText s (accessLog b xp X) := by
  obtain ⟨_, init, start⟩ := start_exact l d wide
  have first : Observed (block initOps) s [none, none, none] :=
    Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl
  have ww : w ≤ (W.env 0).width := (le_max_right ..).trans wide
  exact first.seq init rfl (Observed.countdown (reg := 20) (I := Filling b xp X)
    (f := cellLog b xp X) (ticks := 7) (fun _ => rfl) (fun _ _ h => h.cursor.left)
    (fun _ _ h => h.control l) (fun _ _ hj h => h.step l fit ww hj)
    (fun i _ h => cell_observed l i h) start)

/-- The only indirect operands are original signed coefficients and
new tags. In particular the old contents of the destination are irrelevant. -/
def Allowed (s : Memory) (b xp u n w : ℕ) : Option Access → Prop
  | none => True
  | some (.read a x) =>
      a ∈ rg b (u*n) ∧ a ∉ rg xp (u*n) ∧ s a = x ∧ bits x ≤ w
  | some (.write a x) =>
      ∃ i : Fin (u*n), a = xp+i.val ∧ x = s (b+i.val) % 2 + 1 ∧ (x = 1 ∨ x = 2)

theorem indirect_safe (l : Layout W b xp u n) (d : Entry b xp X t.mem)
    (fit : FitsTable w X) (wide : width u n w ≤ (W.env 0).width)
    (live : t.halted = false) (code : At P t.pc (parityProgram t.pc)) :
    ∀ j < ticks u n, ∀ v ∈ (run P j t).support,
      Allowed t.mem b xp u n w (indirect v.mem P[v.pc]?) := by
  have no : Allowed t.mem b xp u n w none := trivial
  have ok : ∀ a ∈ accessLog b xp X, Allowed t.mem b xp u n w a := by
    rw [accessLog, List.forall_mem_append]
    refine ⟨by simp [no], Edge.loopLog_all no ?_ _ _⟩
    intro i
    have mem := LabelMaterial.slot_mem b i
    have word := Edge.tableAt_iff_flat.mp d.data i
    have read : Allowed t.mem b xp u n w (some (.read (b+i.val) (X i.divNat i.modNat))) :=
      ⟨mem, Finset.disjoint_left.mp l.free mem, word, fit _ _⟩
    have write : Allowed t.mem b xp u n w
        (some (.write (xp+i.val) (X i.divNat i.modNat % 2 + 1))) :=
      ⟨i, rfl, by rw [word], by omega⟩
    simp [cellLog, no, read, write]
  intro j hj v hv
  have len : j < (accessLog b xp X).length := by rwa [log_length]
  rw [accesses l d fit wide P t rfl live code j len v hv]
  exact ok _ (List.getElem_mem len)

theorem parity_placed (l : Layout W b xp u n) (d : Entry b xp X t.mem)
    (fit : FitsTable w X) (wide : width u n w ≤ (W.env 0).width)
    (live : t.halted = false) (code : At P t.pc (parityProgram t.pc)) (limit : t.pc+15 ≤ L) :
    ∃ v, Returned W L P t v 15 (ticks u n) (writes xp u n) ∧
      Result b xp X t.mem v.mem ∧ Follows P t (accessLog b xp X) ∧
      ∀ j ≤ ticks u n, ∀ y ∈ (run P j t).support,
        Frame xp u n t.mem y.mem ∧ Entry b xp X y.mem := by
  obtain ⟨_, path, done⟩ := parity_exact l d fit wide
  obtain ⟨v, ret, post⟩ := LabelMaterial.placed (post := Result b xp X t.mem)
    path done live code limit
  refine ⟨v, ret, post, accesses l d fit wide P t rfl live code, ?_⟩
  intro j hj y hy
  have fr := ret.frame j hj y hy
  exact ⟨frame_of l.dst.high fr, d.keep l fr⟩

theorem window_wide (H u n w : ℕ) : width u n w ≤ ((window H u n w).env 0).width := by
  simp only [Window.env, window]
  omega

/-- Caller-supplied addresses and physical words suffice. Even the source
table in the result is reconstructed from the initial memory. -/
theorem from_memory (l : Layout (window H u n w) b xp u n)
    (ru : t.mem 100 = (u : ℤ)) (rn : t.mem 101 = (n : ℤ))
    (rb : t.mem 103 = (b : ℤ)) (rx : t.mem 208 = (xp : ℤ))
    (fit : RegionFits t.mem b (u*n) w)
    (live : t.halted = false) (code : At P t.pc (parityProgram t.pc)) (limit : t.pc+15 ≤ L) :
    ∃ v, Returned (window H u n w) L P t v 15 (ticks u n) (writes xp u n) ∧
      Result b xp (tableView t.mem b u n) t.mem v.mem ∧
      v.time ≤ t.time + bitCost H L u n w ∧
      (∀ i : Fin (u*n), v.mem (xp+i.val) = t.mem (b+i.val) % 2 + 1) ∧
      (∀ j ≤ ticks u n, ∀ y ∈ (run P j t).support, Frame xp u n t.mem y.mem) ∧
      (∀ j < ticks u n, ∀ y ∈ (run P j t).support,
        Allowed t.mem b xp u n w (indirect y.mem P[y.pc]?)) := by
  have d : Entry b xp (tableView t.mem b u n) t.mem :=
    ⟨ru, rn, rb, rx, fun _ _ => rfl⟩
  obtain ⟨v, ret, done, _, pre⟩ := parity_placed l d fit.rows (window_wide ..) live code limit
  refine ⟨v, ret, done, by rw [← cost_eq]; exact ret.time, ?_,
    fun j hj y hy => (pre j hj y hy).1, indirect_safe l d fit.rows (window_wide ..) live code⟩
  intro i
  rw [Edge.tableAt_iff_flat.mp done.words i, Edge.tableAt_iff_flat.mp d.data i]

#print axioms accessLog
#print axioms log_length
#print axioms accesses
#print axioms indirect_safe
#print axioms parity_placed
#print axioms from_memory

end CVPRelease.ParityRows
