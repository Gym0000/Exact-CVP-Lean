import ExactCVP.ReleaseDynLoop

/-! # A complete SVP batch at one constant-size call site -/
namespace CVPRelease.Dyn
open LinftySVP.Algorithm (Program State WellFormed run EveryExecution)
open SVPBoost (Reply Ready)
open CVPRelease.Flow
open Spec (Basis Coeff svpBits)

variable {H S : Program} {F p out d base T m n k : ℕ} {s : State} {Q : Basis m n}

def ticks (n L T k : ℕ) := 2 + k*(ShotStore.shotTicks n L T+1)
def price (F p pc len k n L T : ℕ) :=
  SVPBoost.blockPrice F (pc+2)*2 + k*(cap F p (pc+2) len k n L T).time

structure Complete (H S : Program) (F p out d base T k : ℕ) (s : State)
    (Q : Basis m n) (μ : PMF (Exit (SVPBoost.Tape n))) : Prop where
  physical : Segment H s (ticks n (svpBits Q).length T k) μ
  law : μ.map Exit.value = SVPBoost.tapes S Q T k
  valid : ∀ y ∈ μ.support, y.state.pc = s.pc+(program s.pc S).length ∧
    Ready F p out d n y.state (svpBits Q) ∧
    y.state.mem 125 = 0 ∧ y.state.mem 126 = ((base+k*n : ℕ):ℤ) ∧
    Stored y.state.mem base y.value ∧ y.value.length = k ∧
    (∀ j, 258 ≤ j → j < base → y.state.mem j = s.mem j) ∧
    y.state.time ≤ s.time + price F p s.pc S.length k n (svpBits Q).length T ∧
    y.state.peak ≤ s.peak + 2*(y.state.time-s.time)

/-- The list of optional replies is retained only in the coupled law.
A missing result physically writes a zero vector, exactly as needed by
the first-positive-minimum selection convention. -/
theorem execute (ready : Decode.Start F p out d n s (svpBits Q))
    (high : 258 ≤ base) (room : base+k*n ≤ p) (positive : 0 < k)
    (count : s.mem 125 = (k:ℤ)) (ptr : s.mem 126 = (base:ℤ))
    (pl : Guest.Placed H s.pc (program s.pc S))
    (bounds : EveryExecution S (svpBits Q) (T+1) T T (fun _ => True)) :
    ∃ μ, Complete H S F p out d base T k s Q μ := by
  unfold program at pl
  obtain ⟨t,pre,st⟩ := SVPBoost.save_visit ready (Address.placed_left pl)
  let D := driver H S (s.pc+2) F p out d n k (svpBits Q) T
  let schedule := List.replicate k ()
  have here : Guest.Placed H (s.pc+2) (body (s.pc+2) S) := Address.placed_right pl
  have keep (i : ℕ) (lo : 15 < i) : t.mem i = s.mem i := pre.frame i (by simp; omega)
  have atStart : D.ready schedule t := by
    change Cursor _ _ _ _ _ _ _ _ _ (List.replicate k ()).length t
    rw [List.length_replicate]
    refine ⟨st,?_,(keep _ (by decide)).trans count,le_rfl,
      base,(keep _ (by decide)).trans ptr,high,room⟩
    rw [head,ite_eq_right positive.ne']
    exact pre.pc
  obtain ⟨ν,loop⟩ := Traverse.walk (step here bounds F p out d n k) atStart
  have first : run H 2 s = PMF.pure t := pre.span.run
  have len : schedule.length = k := List.length_replicate
  have full : Segment H s (ticks n (svpBits Q).length T k) (ν.map (Exit.after 2)) := by
    have h := loop.segment.prepend first
    rw [len] at h
    exact h
  refine ⟨_,full,?_,?_⟩
  · rw [PMF.map_comp]
    change ν.map Exit.value = _
    exact loop.law.trans (tape_law S Q T k)
  · intro y hy
    have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s y.state ready.well
      (full.physical y hy)
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have path := loop.valid z hz
    have finish := path.at_end atStart
    change Cursor (s.pc+2) (stop (s.pc+2) S) F p out d n k (svpBits Q) 0 z.state at finish
    obtain ⟨table,last,prior⟩ := rows (D:=D) (fun _ _ _ h => h) path high
      ((keep _ (by decide)).trans ptr)
    obtain ⟨same,_,cost⟩ := path.bound
    rw [len] at last same cost
    have price0 : t.time ≤ s.time + SVPBoost.blockPrice F (s.pc+2)*2 := by
      rw [SVPBoost.blockPrice_eq]
      exact pre.span.time
    refine ⟨?_,finish.start,finish.count,last,table,same,?_,?_,peak⟩
    · change z.state.pc = _
      rw [finish.here,head,ite_eq_left rfl,stop,length]
      omega
    · exact fun j lo hi => (prior j lo hi).trans (keep j (by omega))
    · exact (cost.trans (Nat.add_le_add_right price0 _)).trans_eq (Nat.add_assoc ..)

/-- Read the contiguous result array using only the actual memory,
base, rank and public count. The flag history is not an input. -/
def read (m : ℕ → ℤ) (base n k : ℕ) : List (Coeff n) :=
  List.ofFn fun i : Fin k => fun j : Fin n => m (base+i.val*n+j.val)

theorem observed {μ} (h : Complete H S F p out d base T k s Q μ) :
    μ.map (fun y => read y.state.mem base n k) =
      (SVPBoost.tapes S Q T k).map (List.map (fun r => r.getD 0)) := by
  rw [← h.law,PMF.map_comp]
  apply Repeat.map_on
  intro y hy
  obtain ⟨_,_,_,_,table,len,_⟩ := h.valid y hy
  change read y.state.mem base n k = y.value.map (fun r => r.getD 0)
  rw [← len]
  have eq : read y.state.mem base n y.value.length =
      List.ofFn (fun i : Fin y.value.length => (y.value.get i).getD 0) :=
    congrArg List.ofFn (funext fun i => funext (table i))
  exact eq.trans (by
    have e := congrArg (List.map fun r : Reply n => r.getD 0) (List.ofFn_get y.value)
    rw [List.map_ofFn] at e
    exact e)

#print axioms read
#print axioms execute
#print axioms observed
end CVPRelease.Dyn
