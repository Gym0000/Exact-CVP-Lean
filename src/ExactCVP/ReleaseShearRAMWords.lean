import ExactCVP.ReleaseShearRAMFlow

/-! # Word bounds from the actual run of the unpadded image -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm (Instr init deterministicState bits_add_bound bits_sub_bound
  bits_mul_bound bits_emod_bound)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (PriceTrace relocate Aligned)
open CenterRAM (image consumed)

variable {P : Program} {k a cells d : ℕ} {q : ℕ → State} {op : ℕ → Instr}

/-- The same path supplies the local data bounds and the lookahead used
to bound loaded words. -/
structure LocalPath (P : Program) (k a cells d : ℕ) (q : ℕ → State) (op : ℕ → Instr) : Prop where
  start : (q 0).pc = 0
  finish : (q k).pc = P.length
  first : 0 < a
  ok : flow a P.length 0 P = true
  fetch : ∀ j < k, P[(q j).pc]? = some (op j)
  next : ∀ j < k, q (j+1) = deterministicState (q j) (op j)
  bound : ∀ j < k, InstructionBounds cells d (q j).mem (op j)

theorem LocalPath.later (h : LocalPath P k a cells d q op) {j : ℕ} (hj : j ≤ k)
    {i : Instr} (fetch : P[(q j).pc]? = some i) :
    j < k ∧ op j = i := by
  have lt : j < k := by
    refine lt_of_le_of_ne hj ?_
    rintro rfl
    rw [h.finish, List.getElem?_eq_none le_rfl] at fetch
    contradiction
  exact ⟨lt,Option.some.inj ((h.fetch j lt).symm.trans fetch)⟩

theorem LocalPath.loaded (h : LocalPath P k a cells d q op) (j : ℕ) (hj : j < k)
    (r p : ℕ) (eq : op j = .load r p) : bits ((q j).mem ((q j).mem p).toNat) ≤ d := by
  have ok := (flow_fetch h.ok (h.fetch j hj)).2
  rw [eq,loadOK] at ok
  have step := h.next j hj
  rw [eq] at step
  have pc : (q (j+1)).pc = (q j).pc+1 := by rw [step]; rfl
  have val : (q (j+1)).mem r = (q j).mem ((q j).mem p).toNat := by
    rw [step]
    change ((q j).mem.update r _) r = _
    simp
  obtain ⟨i,get,use⟩ := observed ok
  rw [List.getElem?_drop, Nat.add_zero, ← pc] at get
  obtain ⟨more,inst⟩ := h.later hj get
  rw [← val]
  rcases use with used | ⟨s,b,next,rfl,ne,hit,used⟩
  · rw [← inst] at used
    exact consumed_word used (h.bound _ more)
  · have step' := h.next _ more
    rw [inst] at step'
    have pc' : (q (j+1+1)).pc = (q (j+1)).pc+1 := by rw [step']; rfl
    have keep : (q (j+1+1)).mem r = (q (j+1)).mem r := by
      rw [step']
      change ((q (j+1)).mem.update s _) r = _
      simp [Finsupp.update_apply, ne]
    rw [List.getElem?_drop, ← pc, ← pc'] at hit
    obtain ⟨later,ins⟩ := h.later more hit
    rw [← ins] at used
    rw [← keep]
    exact consumed_word used (h.bound _ later)

private theorem step_word {s : State} {i : Instr} {last : ℕ}
    (ok : sourceOK a last s.pc i = true) (bound : InstructionBounds cells d s.mem i)
    (load : ∀ r p, i = .load r p → bits (s.mem (s.mem p).toNat) ≤ d)
    (num : zone a last s.pc = true → bits (s.mem 20) ≤ 2*d+1)
    (den : zone (a+2) last s.pc = true → bits (s.mem 21) ≤ 2*d+1) (r : ℕ) :
    let u := deterministicState s i
    (u.mem r = s.mem r ∧ sets r i = false) ∨ bits (u.mem r) ≤ 2*d+1 := by
  have upd (z : ℕ) (v : ℤ) (hv : bits v ≤ 2*d+1) {flag : Bool} (unset : r ≠ z → flag = false) :
      ((s.mem.update z v) r = s.mem r ∧ flag = false) ∨ bits ((s.mem.update z v) r) ≤ 2*d+1 := by
    by_cases e : r = z
    · exact .inr (by simpa [e] using hv)
    · exact .inl ⟨by simp [Finsupp.update_apply, e], unset e⟩
  cases i with
  | const z v => exact upd z v (bound.2.trans (by omega)) (fun _ => rfl)
  | add z l b =>
    exact upd z _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
      (fun ne => by simp [sets,Ne.symm ne])
  | sub z l b =>
    exact upd z _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega)) (fun _ => rfl)
  | mul z l b =>
    exact upd z _ ((bits_mul_bound _ _).trans ((Nat.add_le_add
      bound.2.2.2.1 bound.2.2.2.2).trans (by omega))) (fun _ => rfl)
  | ediv z l b =>
    have div : bits (s.mem l / s.mem b) ≤ bits (s.mem l) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact upd z _ ((div.trans bound.2.2.2.1).trans (by omega)) (fun _ => rfl)
  | emod z l b =>
    exact upd z _ ((bits_emod_bound _ _).trans ((Nat.add_le_add
      bound.2.2.2.1 bound.2.2.2.2).trans (by omega))) (fun _ => rfl)
  | load z p =>
    exact upd z _ ((load z p rfl).trans (by omega)) (fun ne => by simp [sets,Ne.symm ne])
  | store p z =>
    have small : bits (s.mem z) ≤ 2*d+1 := by
      by_cases hn : z = 20
      · subst z
        exact num ok
      by_cases hd : z = 21
      · subst z
        exact den ok
      simp [sourceOK] at ok
    exact upd (s.mem p).toNat (s.mem z) small (fun _ => rfl)
  | jmpPos => exact .inl ⟨rfl,rfl⟩
  | _ => cases ok

/-- Dirty scratch is permitted. Once the instruction stream establishes
a store source, its value fits even before its first use. -/
theorem LocalPath.small (h : LocalPath P k a cells d q op) (j : ℕ) (hj : j ≤ k) :
    (∀ r, (q j).mem r = (q 0).mem r ∨ bits ((q j).mem r) ≤ 2*d+1) ∧
    (zone a P.length (q j).pc = true → bits ((q j).mem 20) ≤ 2*d+1) ∧
    (zone (a+2) P.length (q j).pc = true → bits ((q j).mem 21) ≤ 2*d+1) := by
  induction j with
  | zero =>
    have pos := h.first
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩ <;> simp [zone,h.start,show a ≠ 0 by omega]
  | succ j ih =>
    obtain ⟨old,num,den⟩ := ih (by omega)
    have cert := (flow_fetch h.ok (h.fetch j hj)).1
    rw [Nat.zero_add, valid, Bool.and_eq_true, Bool.and_eq_true] at cert
    have now := step_word cert.1.1 (h.bound j hj) (h.loaded j hj) num den
    rw [h.next j hj]
    refine ⟨fun r => ?_,fun on => ?_,fun on => ?_⟩
    · rcases now r with ⟨e,_⟩ | small
      · rw [e]
        exact old r
      · exact .inr small
    · rcases now 20 with ⟨e,off⟩ | small
      · rw [e]
        exact num ((edge_step cert.1.2 on).resolve_right (by simp [off]))
      · exact small
    · rcases now 21 with ⟨e,off⟩ | small
      · rw [e]
        exact den ((edge_step cert.2 on).resolve_right (by simp [off]))
      · exact small

#print axioms LocalPath.loaded
#print axioms LocalPath.small
end CVPRelease.ShearRAM
