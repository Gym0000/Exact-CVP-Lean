import ExactCVP.ReleaseCleanJointConsumer

/-! # Empty streams, negative margins and cutoff rejection -/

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

theorem no_winners {v b : Mem} (h : Result v B c dst A t X V xs b)
    (none : representatives A t xs = []) :
    b 215 = 0 ∧ b 220 = 0 ∧ b 41 = 0 ∧ TrimRAM.readIDs b = [] ∧ TrimRAM.readRows n b = [] ∧
    (∀ i < xs.length, b (c.scores+i) = v (c.scores+i) ∧ b (c.ids+i) = v (c.ids+i)) ∧
    ∀ i < xs.length*n, b (dst+i) = v (dst+i) := by
  have out := h.trimmed.physical
  have eq : answer c A t xs = [] := by rw [answer, none]; rfl
  refine ⟨?_, ?_, ?_, ?_, h.trimmed.read.trans eq, ?_, ?_⟩
  · rw [out.index.ready.input.resident.count, none]; rfl
  · rw [out.index.ready.low, none]; rfl
  · exact h.trimmed.length.trans (by rw [show CleanList.checked _ _ _ = [] from eq]; rfl)
  · rw [out.ids, none]; rfl
  · intro i hi
    exact ⟨h.kept.scoreTail i (by simp [none]) hi, h.kept.idTail i (by simp [none]) hi⟩
  · exact fun i hi => h.kept.outputTail i (by simp [eq]) hi

theorem empty_high (scale : Scaled A t c.e X V) {j : ℕ} (high : 256 < j) :
    j ∉ writes B c dst A t X V [] := by
  have none : representatives A t [] = [] := (scale.gather []).symm.trans rfl
  have ids0 : ids X V [] = [] := rfl
  rw [writes_eq, Finset.mem_union, later_high high, none, ids0]
  have tr := TrimRAM.empty c (values X V ([] : List (Coeff n)))
  have h := Represent.empty_high (B := B) (X := X) (V := V) high
  simp only [tr, List.length_nil, zero_mul, mem_rg, h, false_or]
  omega

theorem empty_budget (scale : Scaled A t c.e X V) :
    budget c A t X V [] = 101 + 5*c.exp := by
  have none : representatives A t [] = [] := (scale.gather []).symm.trans rfl
  have ids0 : ids X V [] = [] := rfl
  rw [budget, scoredTicks, Represent.ticksFor_eq, gatherTicks, DistinctRows.gather_rate,
    none, ids0]
  simp [finishTicks, TrimRAM.ticks, TrimRAM.filterTicks, TrimRAM.indexTicks, TrimRAM.minTicks,
    TrimRAM.powerTicks, TrimRAM.scanTicks, TrimRAM.cutTicks, TrimRAM.gatherTicks,
    TrimRAM.empty, TrimRAM.survivors_eq]
  omega

/-- The empty run still executes the adapters, minimum fallback and
doubling loop. No high cell can be written at any prefix. -/
theorem empty_placed (l : Layout W B c dst 0 m n) (input : Input B c dst X V [] s.mem)
    (fit : Represent.Fits w X V []) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q) (live : s.halted = false)
    (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed W (s.pc+320) B c dst A t X V [] P s z k ∧
      k ≤ 101 + 5*c.exp ∧ z.mem 215 = 0 ∧ z.mem 220 = 0 ∧ z.mem 41 = 0 ∧
      z.mem 22 = ((2^c.exp : ℕ) : ℤ) ∧ TrimRAM.readRows n z.mem = [] ∧
      ∀ j ≤ k, ∀ v ∈ (execute P j s).support, ∀ r, 256 < r → v.mem r = s.mem r := by
  obtain ⟨z, k, h⟩ := placed l input fit wide scale qpos live code le_rfl
  obtain ⟨num, low, count, _, rows, _⟩ := no_winners h.result ((scale.gather []).symm.trans rfl)
  exact ⟨z, k, h, h.phase.path.bound.trans_eq (empty_budget scale), num, low, count,
    h.result.measured.2.1, rows, fun j hj v hv r high =>
      h.phase.path.prefixFrame j hj v hv r (empty_high scale high)⟩

theorem negative_run {v : Mem} (l : Layout W B c dst xs.length m n)
    (input : Input B c dst X V xs v) (fit : Represent.Fits w X V xs)
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (neg : c.b < 0) :
    Runs W text v (ticks c xs.length m n) (writes B c dst A t X V xs)
      (fun b => Result v B c dst A t X V xs b ∧ b 41 = 0 ∧ b 46 = -b 22 ∧
        TrimRAM.readIDs b = [] ∧ TrimRAM.readRows n b = [] ∧
        ∀ i < xs.length*n, b (dst+i) = v (dst+i)) := by
  have hm : margin c < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast neg) (by exact_mod_cast qpos)
  have raw := CleanList.trim_negative A t hm (representatives A t xs)
  have eq : answer c A t xs = [] := by simp [answer, raw, CleanList.checked]
  apply (run l input fit wide scale qpos).result
  intro b _ h
  have measured := h.measured.2.2.1
  rw [raw, List.length_nil, Int.natCast_zero] at measured
  refine ⟨h, ?_, by omega, ?_, h.trimmed.read.trans eq,
    fun i hi => h.kept.outputTail i (by simp [eq]) hi⟩
  · have len : b 41 = ((answer c A t xs).length : ℤ) := h.trimmed.length
    rw [len, eq]; rfl
  · rw [h.trimmed.physical.ids, TrimRAM.negative h.scaled hm]; rfl

theorem overflow_run {v : Mem} (l : Layout W B c dst xs.length m n)
    (input : Input B c dst X V xs v) (fit : Represent.Fits w X V xs)
    (wide : width c w m n ≤ W.width) (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (overflow : 2^(c.a+18*c.d) < (CleanList.trim A t (margin c) (representatives A t xs)).length) :
    Runs W text v (ticks c xs.length m n) (writes B c dst A t X V xs)
      (fun b => Result v B c dst A t X V xs b ∧ 0 < b 46 ∧ b 41 = 0 ∧
        TrimRAM.readIDs b = [] ∧ TrimRAM.readRows n b = [] ∧
        ∀ i < xs.length*n, b (dst+i) = v (dst+i)) := by
  apply (run l input fit wide scale qpos).result
  intro _ _ h
  have pos := h.measured.2.2.2.mpr overflow
  exact ⟨h, pos, h.cutoff.1 pos⟩

#print axioms no_winners
#print axioms empty_placed
#print axioms negative_run
#print axioms overflow_run

end CVPRelease.CleanJoint
