import ExactCVP.ReleaseReverseRAMTrace

/-! # Width of all changed words on arbitrary dirty entry -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)
open CenterRAM (image image_at relocated relocate_load consumed)

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound)

variable {P : Program} {s z : State} {pc base k cells d : ℕ} {m : Memory} {i : Instr}
  {states : ℕ → State} {ops : ℕ → Instr}

/-- Registers known to be initialized at this point on the actual path. -/
def seeded (base pos a : ℕ) : Prop :=
  (a = 21 ∧ base < pos) ∨ (a = 244 ∧ base+186 < pos ∧ pos < base+383)

private theorem crosses (ok : legal pc i = true) (inside : pc < 383) (a : ℕ)
    (need : seeded base ((relocate base i).exec (base+pc) m).1 a) :
    seeded base (base+pc) a ∨ (pc = 0 ∧ a = 21) ∨ (pc = 186 ∧ a = 244) := by
  have jump : ((relocate base i).exec (base+pc) m).1 = base+pc+1 ∨
      ∃ t, ((relocate base i).exec (base+pc) m).1 = base+t ∧
        0 < pc ∧ (pc ≤ 186 → t ≤ 186 ∨ 383 ≤ t) := by
    cases i with
    | jmpPos r t =>
      have valid := legal_jump ok
      simp only [relocate, FasterSVP.RAM.Instr.exec]
      split
      · exact .inr ⟨t, rfl, valid⟩
      · exact .inl rfl
    | halt => cases ok
    | _ => exact .inl rfl
  unfold seeded at *
  rcases jump with e | ⟨t, e, pos, skip⟩ <;> omega

private theorem seed_width (check : seeds pc i = true)
    (bound : InstructionBounds cells d m (relocate base i)) (a : ℕ)
    (hit : (pc = 0 ∧ a = 21) ∨ (pc = 186 ∧ a = 244)) :
    bits (((relocate base i).exec (base+pc) m).2 a) ≤ 2*d+1 := by
  rcases hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [seeds] at check
    subst i
    simp [relocate, FasterSVP.RAM.Instr.exec]
  · simp [seeds] at check
    subst i
    have add := bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2
    simp [relocate, FasterSVP.RAM.Instr.exec]
    exact add.trans (by omega)

private theorem step_width (ok : legal pc i = true)
    (bound : InstructionBounds cells d m (relocate base i))
    (load : ∀ r p, i = .load r p → bits (((relocate base i).exec (base+pc) m).2 r) ≤ d)
    (initWord : ∀ a, seeded base (base+pc) a → bits (m a) ≤ 2*d+1) (a : ℕ) :
    ((relocate base i).exec (base+pc) m).2 a = m a ∨
      bits (((relocate base i).exec (base+pc) m).2 a) ≤ 2*d+1 := by
  have upd (r : ℕ) (v : ℤ) (hv : bits v ≤ 2*d+1) :
      (m.update r v) a = m a ∨ bits ((m.update r v) a) ≤ 2*d+1 := by
    by_cases e : a = r
    · right
      simpa [e] using hv
    · left
      simp [Finsupp.update_apply, e]
  cases i with
  | const r v => exact upd r v (bound.2.trans (by omega))
  | add r l b => exact upd r _ ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l b => exact upd r _ ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l b => exact upd r _ ((AtanLoop.product_bits bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | ediv r l b =>
    have div : bits (m l / m b) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact upd r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | emod r l b =>
    apply upd r (m l % m b)
    by_cases hz : m b = 0
    · rw [hz, Int.emod_zero]
      exact bound.2.2.2.1.trans (by omega)
    have nonneg := Int.emod_nonneg (m l) hz
    have lt := Int.emod_lt (m l) hz
    have le : (m l % m b).natAbs ≤ (m b).natAbs := by omega
    exact (Nat.size_le_size le).trans (bound.2.2.2.2.trans (by omega))
  | load r p =>
    by_cases e : a = r
    · subst a
      exact .inr ((load r p rfl).trans (by omega))
    · left
      change (m.update r _) a = _
      simp [Finsupp.update_apply, e]
  | store p r =>
    apply upd (m p).toNat (m r)
    apply initWord
    have valid := legal_store ok
    unfold seeded
    omega
  | jmpPos => exact Or.inl rfl
  | _ => cases ok

/-- This bound includes transient products, loaded words and indirect
stores. The second disjunct retains arbitrary untouched caller data. -/
theorem prefix_words (tr : PriceTrace P s z k states ops)
    (data : LocalPrefix P s.pc s k cells d) (exitPc : z.pc = s.pc+383)
    (j : ℕ) (hj : j ≤ k) (a : ℕ) :
    bits ((states j).mem a) ≤ 2*d+1 ∨
      (states j).mem a = s.mem a ∧ ¬seeded s.pc (states j).pc a := by
  induction j generalizing a with
  | zero =>
    rw [tr.start]
    right
    exact ⟨rfl, by unfold seeded; omega⟩
  | succ j ih =>
    obtain ⟨_, pc, i, pos, inside, fetch, check, ok, bound, after⟩ :=
      data j hj _ (tr.support (by omega))
    have actual := tr.next j hj
    rw [← Option.some.inj (fetch.symm.trans (tr.fetch j hj))] at actual
    have mem : (states (j+1)).mem = ((relocate s.pc i).exec (s.pc+pc) (states j).mem).2 := by
      rw [actual, ← pos]
      rfl
    have next : (states (j+1)).pc = ((relocate s.pc i).exec (s.pc+pc) (states j).mem).1 := by
      rw [actual, ← pos]
      rfl
    have load (r p : ℕ) (e : i = .load r p) :
        bits (((relocate s.pc i).exec (s.pc+pc) (states j).mem).2 r) ≤ d := by
      obtain ⟨lim, op, read, use⟩ := after r p e
      have nxt : (states (j+1)).pc = (states j).pc+1 := by rw [actual, e]; rfl
      have later : j+1 < k := by
        refine lt_of_le_of_ne hj fun eq => ?_
        rw [eq, tr.finish, exitPc] at nxt
        omega
      have live := (data _ later _ (tr.support hj)).1
      rw [← nxt] at read
      rw [← mem]
      exact consumed_bits use (data.bounds _ later _ (tr.support hj) live _ read)
    have initWord (l : ℕ) (need : seeded s.pc (s.pc+pc) l) :
        bits ((states j).mem l) ≤ 2*d+1 := by
      rw [← pos] at need
      exact (ih (by omega) l).resolve_right (fun h => h.2 need)
    rw [mem, next]
    rcases step_width ok bound load initWord a with same | small
    · by_cases need : seeded s.pc (((relocate s.pc i).exec (s.pc+pc) (states j).mem).1) a
      · left
        rcases crosses ok inside a need with prev | hit
        · rw [same]
          exact initWord a prev
        · exact seed_width check bound a hit
      · rw [same]
        exact (ih (by omega) a).imp_right fun h => ⟨h.1, need⟩
    · exact .inl small

#print axioms prefix_words

end CVPRelease.ReverseRAM
