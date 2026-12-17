import ExactCVP.ReleaseCleanJointBoundary

/-! # Singleton and zero-stride inputs, with arbitrary parity capacity -/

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

theorem singleton_answer (x : Coeff n) (h : representatives A t xs = [x])
    (nonneg : 0 ≤ margin c) : answer c A t xs = [x] := by
  have trim : CleanList.trim A t (margin c) [x] = [x] := by
    simp [CleanList.trim, Tiny.pick_cons, RationalChart.Exact.add_eq, Tiny.score_eq]
    change CVPBase.Distance.squared A t x ≤ CVPBase.Distance.squared A t x + margin c
    exact le_add_of_nonneg_right nonneg
  have cap : [x].length ≤ Nat.pow 2 (c.a + 18*c.d) := Nat.one_le_pow _ 2 (by decide)
  rw [answer, h, trim, CleanList.checked, ite_eq_left cap]

theorem zero_stride {A : Basis m 0} {X : IntTable m 0} {xs : List (Coeff 0)} {v : Mem}
    (ne : xs ≠ []) (l : Layout W B c dst xs.length m 0) (input : Input B c dst X V xs v)
    (fit : Represent.Fits w X V xs) (wide : width c w m 0 ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q) (nonneg : 0 ≤ margin c) :
    Runs W text v (ticks c xs.length m 0) (writes B c dst A t X V xs)
      (fun b => Result v B c dst A t X V xs b ∧ b 215 = 1 ∧ b 41 = 1 ∧
        TrimRAM.readRows 0 b = [0] ∧ b B.work.out = 0 ∧
        b c.scores = ScoreRAM.score X V 0 ∧ WordsAt b dst []) := by
  apply (run l input fit wide scale qpos).result
  intro b _ h
  have rep := Represent.zero_representatives A t xs ne
  have eq := singleton_answer _ rep nonneg
  have len : b 41 = ((answer c A t xs).length : ℤ) := h.trimmed.length
  have num := h.trimmed.physical.index.ready.input.resident.count
  have data := h.trimmed.physical.index.ready.input.resident.data
  rw [rep] at num data
  rw [eq] at len
  obtain ⟨a, first, keep⟩ := h.before
  have pos := List.length_pos_of_ne_nil ne
  have old := first.result.words
  rw [ParityKeys.zero_pairs A t xs ne] at old
  have save := keep (B.work.out+0) (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_right _ (WinnerRAM.mem_buffers.mpr (.inr (by omega))))))
  refine ⟨h, num, len, h.trimmed.read.trans eq, save.trans ?_, data 0, ?_⟩
  · exact old ⟨0, by simp⟩
  · exact h.words

/-- A single observed parity occupies only one cell of each dictionary.
This holds uniformly in n, even if 2^n dwarfs the step count. -/
theorem singleton_placed (x : Coeff n) (l : Layout W B c dst 1 m n)
    (input : Input B c dst X V [x] s.mem) (fit : Represent.Fits w X V [x])
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (nonneg : 0 ≤ margin c) (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed W (s.pc+320) B c dst A t X V [x] P s z k ∧
      z.mem 41 = 1 ∧ TrimRAM.readRows n z.mem = [x] ∧
      z.mem c.scores = ScoreRAM.score X V x ∧
      (writes B c dst A t X V [x]).card ≤ 129+2*n ∧
      ∀ j ≤ k, ∀ v ∈ (execute P j s).support, ∀ r < 2^n, (ParityKeys.key x).toNat ≠ r →
        v.mem (B.work.last+r) = s.mem (B.work.last+r) ∧
        v.mem (B.work.winner+r) = s.mem (B.work.winner+r) ∧
        v.mem (B.work.best+r) = s.mem (B.work.best+r) := by
  obtain ⟨z, k, h⟩ := placed l input fit wide scale qpos live code le_rfl
  have rep : representatives A t [x] = [x] := rfl
  have eq := singleton_answer _ rep nonneg
  have len : z.mem 41 = ((answer c A t [x]).length : ℤ) := h.result.trimmed.length
  rw [eq] at len
  have data := h.result.trimmed.physical.index.ready.input.resident.data
  rw [rep] at data
  refine ⟨z, k, h, len, h.result.trimmed.read.trans eq, data 0, ?_, ?_⟩
  · simpa [← Nat.add_assoc] using space_bound scale qpos B dst [x]
  · intro j hj v hv r hr absent
    apply (h.every j hj v hv).original.sparse.absent r hr
    intro i
    change Fin 1 at i
    fin_cases i
    exact absent

#print axioms zero_stride
#print axioms singleton_placed

end CVPRelease.CleanJoint
