import ExactCVP.ReleaseCleanSetupTests

/-! # Empty dimensions and a rank-128 sparse call -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

namespace Test

variable {s : CPU} {P : Prog}

def single (n : ℕ) : Descriptor := ⟨258,258,258,258+n,0,0,1,0,1⟩

/-- The only initialized high memory is the one input row. -/
noncomputable def singleton (n : ℕ) (v : Mem) : Mem :=
  load (single n) 1 0 n (v.filter (fun j => ¬(258 ≤ j ∧ j < 258+n)))

theorem one_input (n : ℕ) (v : Mem) :
    Input (single n) (0 : IntTable 0 n) 0 [0] (singleton n v) := by
  refine ⟨args .., fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  intro i j
  change Fin 1 at i
  fin_cases i
  change singleton n v (258+0*n+j.val) = 0
  rw [zero_mul, Nat.add_zero, singleton, high _ _ _ _ _ _ (by omega)]
  simp [j.isLt]

theorem one (n : ℕ) (v : Mem) (mem : s.mem = singleton n v)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (single n) (0 : Basis 0 n) 0 0 0 [0] P s z k ∧
      z.mem 41 = 1 ∧ TrimRAM.readRows n z.mem = [0] ∧
      z.mem 248 = ((258+n+5+3*2^n+2*n : ℕ) : ℤ) ∧
      k ≤ 2*rate 1 0 n ∧
      (writes (single n) (0 : Basis 0 n) 0 0 0 [0]).card ≤ 166+2*n := by
  have hi : High (single n) 1 0 n := by constructor <;> simp [single]
  have scale : Scaled (0 : Basis 0 n) 0 (single n).e 0 0 :=
    ⟨by change (0 : ℤ) < 1; decide, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨z, k, p⟩ := placed hi (by rw [mem]; exact one_input n v) scale
    (by change (0 : ℤ) < 1; decide) live code le_rfl
  have eq : answer (single n) (0 : Basis 0 n) 0 [0] = [0] :=
    CleanJoint.singleton_answer (c := params (single n) 1 n) _ rfl (by
      simp [CleanJoint.margin, params, single])
  have next := p.out.next
  rw [nextFree_eq, List.length_singleton, one_mul] at next
  have count := p.out.count
  rw [eq] at count
  refine ⟨z, k, p, count, p.out.rows.trans eq, next, p.phase.path.bound.trans (ticks_le ..), ?_⟩
  simpa [← Nat.add_assoc] using space_bound scale p.qpos [0]

theorem sparse128 (v : Mem) (mem : s.mem = singleton 128 v)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (single 128) (0 : Basis 0 128) 0 0 0 [0] P s z k ∧
      z.mem 41 = 1 ∧ z.mem 248 = ((647+3*2^128 : ℕ) : ℤ) ∧ k ≤ 10000 ∧
      (writes (single 128) (0 : Basis 0 128) 0 0 0 [0]).card ≤ 422 := by
  obtain ⟨z, k, p, count, _, next, steps, space⟩ := one 128 v mem live code
  exact ⟨z, k, p, count, next, p.phase.path.bound.trans (by decide), space⟩

theorem zero_stride (v : Mem) (mem : s.mem = singleton 0 v)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (single 0) (0 : Basis 0 0) 0 0 0 [0] P s z k ∧
      z.mem 41 = 1 ∧ TrimRAM.readRows 0 z.mem = [0] ∧ z.mem 218 = 266 ∧ z.mem 248 = 266 ∧
      WordsAt z.mem 266 [] := by
  obtain ⟨z, k, p, count, read, next, _⟩ := one 0 v mem live code
  exact ⟨z, k, p, count, read, p.out.address, next, wordsAt_nil z.mem 266⟩

theorem empty (v : Mem) (mem : s.mem = load (single 0) 0 0 0 v)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (s.pc+381) (single 0) (0 : Basis 0 0) 0 0 0 [] P s z k ∧
      z.mem 41 = 0 ∧ z.mem 248 = 261 ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support, ∀ i, 256 < i → b.mem i = v i := by
  have hi : High (single 0) 0 0 0 := by constructor <;> decide
  have scale : Scaled (0 : Basis 0 0) 0 (single 0).e 0 0 :=
    ⟨by decide, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have input : Input (single 0) (0 : IntTable 0 0) 0 [] s.mem := by
    rw [mem]
    exact ⟨args .., fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨z, k, p, _, _, count, _, _, next, frame⟩ := empty_placed hi input scale
    (by decide) live code
  refine ⟨z, k, p, count, next, ?_⟩
  intro j hj b hb i hi'
  rw [frame j hj b hb i hi', mem, high _ _ _ _ _ _ (by omega)]

#print axioms sparse128
#print axioms zero_stride
#print axioms empty

end Test

end CVPRelease.CleanSetup
