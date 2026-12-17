import ExactCVP.ReleaseCleanJointPhases

/-! # One execution and its prefix frame in an arbitrary surrounding program -/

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

/-- From the caller's entry through the exact return, with each phase
beginning in the CPU state returned by the previous phase. -/
structure Placed (W : Window) (L : ℕ) (B : Bases) (c : Params) (dst : ℕ)
    (A : Basis m n) (t : Fin m → ℚ) (X : IntTable m n) (V : Fin m → ℤ)
    (xs : List (Coeff n)) (P : Prog) (s z : CPU) (k : ℕ) : Prop where
  phase : Phase W L text P s z k (budget c A t X V xs) (writes B c dst A t X V xs)
  parts : ∃ a b i, k = i + gatherTicks (ids X V xs).length +
      finishTicks c (values X V (representatives A t xs)) n ∧
    Phase W L Represent.text P s a i (Represent.ticksFor xs.length m n (ids X V xs).length)
      (Represent.writes B X V xs) ∧
    First s.mem B c dst A t X V xs a.mem ∧
    GatherSpan W L B c dst A t X V xs P a b ∧
    FinishSpan W L B c dst A t X V xs P b z
  result : Result s.mem B c dst A t X V xs z.mem
  steps : k ≤ ticks c xs.length m n
  every : ∀ j ≤ k, ∀ v ∈ (execute P j s).support,
    Preserved s.mem B c dst A t X V xs v.mem

theorem Placed.charge (h : Placed W L B c dst A t X V xs P s z k)
    (small : (max W.hi L).size ≤ d) :
    z.time ≤ s.time + timeBound c xs.length m n W.width d :=
  h.phase.path.time.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_left _ h.steps).trans (time_le small)) _)

/-- The same output memory and tick count also witness the returning
contract. In particular this contract uses the actual prefix certificate. -/
theorem Placed.runs (h : Placed W L B c dst A t X V xs P s z k) :
    Runs W text s.mem (ticks c xs.length m n) (writes B c dst A t X V xs)
      (fun v => v = z.mem ∧ Result s.mem B c dst A t X V xs v) :=
  ⟨z.mem, k, h.phase.trace.steps, h.steps, ⟨rfl, h.result⟩,
    h.phase.trace.frame, h.phase.trace.writes⟩

theorem placed (l : Layout W B c dst xs.length m n) (input : Input B c dst X V xs s.mem)
    (fit : Represent.Fits w X V xs) (wide : width c w m n ≤ W.width)
    (scale : Scaled A t c.e X V) (qpos : 0 < c.q)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+320 ≤ L) :
    ∃ z k, Placed W L B c dst A t X V xs P s z k := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq scoredText finishText)) s.pc) at code
  have prefixCode : AtPC P s.pc (codeAt ctl (lowered (.seq Represent.text gatherText)) s.pc) :=
    code.first
  obtain ⟨a, i, initial, first⟩ := phase_run (represent_run l input fit wide scale) live
    prefixCode.first (L := L) (by rw [Represent.size]; omega)
  have pc : a.pc = s.pc+195 := initial.path.pc
  obtain ⟨b, gather⟩ := gather_placed l fit wide scale first initial.path.live
    (initial.next prefixCode) (L := L) (by omega)
  have mid := initial.join gather.phase live prefixCode
  have pc₂ : b.pc = s.pc+227 := mid.path.pc
  obtain ⟨z, last⟩ := finish_placed l fit wide scale qpos gather.scored mid.path.live
    (mid.next code) (L := L) (by omega)
  have full := mid.join last.phase live code
  have hs := fit.scores (score_width wide)
  exact ⟨z, _, full, ⟨a, b, i, rfl, initial, first, gather, last⟩,
    result l input hs scale qpos first gather.phase.trace.frame last.phase.trace.frame last.out,
    full.path.bound.trans (budget_le scale xs),
    fun j hj v hv => preserved l input hs scale qpos (full.path.prefixFrame j hj v hv)⟩

/-- Overflow can never clear, partially fill or otherwise change the
caller-supplied payload area, even temporarily. -/
theorem Placed.overflow (h : Placed W L B c dst A t X V xs P s z k)
    (tooMany : 2^(c.a+18*c.d) < (CleanList.trim A t (margin c) (representatives A t xs)).length) :
    0 < z.mem 46 ∧ z.mem 41 = 0 ∧ TrimRAM.readRows n z.mem = [] ∧
    ∀ j ≤ k, ∀ v ∈ (execute P j s).support, ∀ i < xs.length*n, v.mem (dst+i) = s.mem (dst+i) := by
  have pos := h.result.measured.2.2.2.mpr tooMany
  obtain ⟨zero, _, rows, _⟩ := h.result.cutoff.1 pos
  have eq : answer c A t xs = [] := h.result.trimmed.read.symm.trans rows
  exact ⟨pos, zero, rows, fun j hj v hv i hi => (h.every j hj v hv).outputTail i (by simp [eq]) hi⟩

#print axioms Placed.charge
#print axioms Placed.runs
#print axioms placed
#print axioms Placed.overflow

end CVPRelease.CleanJoint
