import ExactCVP.ReleaseMoveStreamSupport

/-! # A placed runtime-counted test with dirty scratch and no guest hypothesis -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

namespace Boundary

open LinftySVP.Algorithm (init)
variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}

/-- At height and rank zero all pivots are rejected. The same image works
even if nothing whatsoever is assumed about the embedded guest. -/
theorem empty_step (site : Sites H S pc) (T : Cost) :
    Traverse.Step (body H S T (0 : Basis 0 0) 0 1 b 0 0 D pc) := by
  constructor
  intro i is s r
  obtain ⟨atHead,live,well,bd,P,o,p,hi⟩ :=
    (show Ready S (0 : Basis 0 0) 0 1 b 0 0 D pc (is.length+1) s from r)
  rw [nextPC,ite_eq_left (Nat.succ_pos _)] at atHead
  obtain ⟨ν,g⟩ := MoveOne.Boundary.empty_run 0 0 T p.entry live well
    (by rw [atHead]; exact site.draw)
  obtain ⟨μ,seg,law,after⟩ := once site atHead p hi bd g
  refine ⟨μ,seg,law,?_⟩
  intro y hy
  obtain ⟨r',cycle,time⟩ := after y hy
  exact ⟨r',⟨P,o,is.length,cycle⟩,time⟩

/-- Fill the entire lower region arbitrarily before installing the ABI.
Cell 258 is scratch and cell 260 is a caller sentinel. -/
noncomputable def initial (old : ℕ → ℤ) (pc k : ℕ) : State :=
  let bank := Finsupp.onFinset (Finset.range 261) (fun i => if i < 261 then old i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra h; simp [h] at hi)
  let a := (((bank.update 210 0).update 211 0).update 212 261).update 100 0
  let c := ((((a.update 101 259).update 102 1).update 103 0).update 104 261).update 105 k
  { init c with pc := pc, time := 71 }

theorem initial_high (old : ℕ → ℤ) (pc k i : ℕ) (hi : 258 ≤ i) :
    (initial old pc k).mem i = if i < 261 then old i else 0 := by
  simp only [initial,init,FasterSVP.RAM.init,Finsupp.update_apply,Finsupp.onFinset_apply]
  split_ifs <;> first | rfl | omega

theorem empty_entry (old : ℕ → ℤ) (pc k : ℕ) (pos : 0 < k) :
    Entry 261 259 261 0 0 k 1 (0 : Mat 0 0) (initial old pc k).mem := by
  refine ⟨⟨⟨by decide,by decide,by decide,by decide,apart_disjoint (.inl (by decide))⟩,
    ⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,fun i => Fin.elim0 i,?_⟩,
    pos,?_,by decide,by simp,apart_disjoint (.inl (by decide)),by simp⟩
  all_goals try solve | simp [initial,init,FasterSVP.RAM.init,Finsupp.update_apply]
  intro i hi
  rw [initial_high _ _ _ _ (by omega),ite_eq_right (by omega)]

theorem empty_words (ls : List (Label 0 0 0))
    (valid : ∀ l ∈ ls, l ∈ (trial S τ (0 : Basis 0 0) 0 0).support) :
    used ls = ls.length * 21 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have plan := (mem_trial _ |>.mp (valid l (List.mem_cons_self ..))).1
    rw [MoveOne.Boundary.empty_plan] at plan
    rw [used_cons,plan,ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)),List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    rfl

theorem zero_rows (a : Memory) (o k : ℕ) :
    read a 0 o k = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,read,Nat.add_zero,ih]
    exact congrArg (fun x => x :: List.replicate k 0) (funext fun i => Fin.elim0 i)

/-- The output starts exactly at the clean boundary. The head executes
k times with an unchanged destination, advancing the frontier by 21 each time. -/
theorem empty (old : ℕ → ℤ) (pre post S : Program) (T : Cost) (pos : 0 < k) :
    let a := initial old pre.length k
    let H := pre ++ code pre.length S ++ post
    ∃ μ, Run H S T (0 : Basis 0 0) 0 1 261 259 261 0 0 k a μ ∧
      a.mem 258 = old 258 ∧
      ∀ z ∈ μ.support, z.state ∈ (run H z.ticks a).support ∧
        z.state.pc = pre.length + (844 + 16*S.length) ∧ z.state.mem 258 = 0 ∧
        z.state.mem 260 = old 260 ∧ z.state.mem 104 = 261 ∧
        z.state.mem 212 = ((261+k*21 : ℕ) : ℤ) ∧ Guest.Clean (261+k*21) z.state.mem ∧
        read z.state.mem 0 261 k = List.replicate k 0 := by
  intro a H
  have ent := empty_entry old pre.length k pos
  have site : At H a.pc (code a.pc S) := embedded pre S post
  have wf : WellFormed a := le_rfl
  let B : Basis 0 0 := 0
  let D := cap 261 k 0 B
  obtain ⟨setup,sites⟩ := parts site
  have hi : 261 ≤ D := (Nat.le_add_right ..).trans (le_max_left ..)
  obtain ⟨v,init,pos,p⟩ := start (W := window D) ent.room ent.one ent.count
    hi (le_max_right ..) rfl setup
  have ready : (body H S T B 0 1 259 0 0 D (a.pc+3)).ready (List.replicate k ()) v := by
    change Ready _ _ _ _ _ _ _ _ _ (List.replicate k ()).length _
    rw [List.length_replicate]
    exact start_ready ent wf init pos p
  obtain ⟨ξ,exec⟩ := Traverse.walk (empty_step sites T) ready
  have g := assemble ent wf site init pos p exec
  refine ⟨_,g,initial_high old pre.length k 258 le_rfl,?_⟩
  intro z hz
  have r := g.result hz
  have words := empty_words _ (((g.history z.value).mp ⟨z,hz,rfl⟩).2)
  rw [r.length] at words
  obtain ⟨cnt,dest,base,_,_,clean,_,keep⟩ := g.exit hz
  have next := r.pc
  rw [length] at next
  rw [words] at base clean
  rw [Nat.mul_zero,Nat.add_zero] at dest
  have sent := keep 260 (by decide) (by decide) (by decide) (by simp)
  exact ⟨r.member,next,cnt,sent.trans (initial_high old pre.length k 260 (by decide)),dest,
    base,clean,zero_rows ..⟩

end Boundary
end CVPRelease.MoveStream
