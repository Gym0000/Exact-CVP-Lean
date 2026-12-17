import ExactCVP.ReleaseCorrInitZero

/-!
# Complete returning programs

The supplied placement can have arbitrary surrounding instructions.
The first program preserves the entry point, the second starts at zero,
and the third changes only the point in the high workspace before calling.
-/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run bits space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun RowAt Observed Log)
open Correction (count)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open CVP.FixedMoves (correct walk)
open CVP.ResidentFuel (result)
open CVP.ResidentRound (point)
open CVP.ResidentPack (coeffWidth)

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

variable {W : Window} {text : Text} {E : Finset ℕ} {log : Log} {j : ℕ}

/-- Enter the caller immediately after the initializer returns. -/
def initCaller := withCaller initText
def zeroCaller := withCaller zeroText
def replaceCaller := withCaller replaceText

theorem initCaller_length (pc : ℕ) : (initCaller pc).length = 176 := by
  rw [initCaller, withCaller, List.length_append, Correction.caller_length]
  rfl

theorem zeroCaller_length (pc : ℕ) : (zeroCaller pc).length = 190 := by
  rw [zeroCaller, withCaller, List.length_append, Correction.caller_length]
  rfl

theorem replaceCaller_length (pc : ℕ) : (replaceCaller pc).length = 146 := by
  rw [replaceCaller, withCaller, List.length_append, Correction.caller_length]
  rfl

abbrev InitCall (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ)) :=
  Launched (p.window m) initText (initTicks n) (initWrites p (count us) n)
    (initLog p m n (count us)) p B t c us

abbrev ZeroCall (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (us : List (Fin n → ℤ)) :=
  Launched (p.window m) zeroText (zeroTicks n) (zeroWrites p (count us) n)
    (zeroLog p m n (count us)) p B t 0 us

abbrev ReplaceCall (p : Config) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (src : ℕ) (x : Fin n → ℤ) (us : List (Fin n → ℤ)) :=
  let dst := p.cp (count us) n
  Launched (copyWindow src dst x) replaceText (replaceTicks n) (rowWrites dst n)
    (transferLog true src dst x) p B t x us

theorem init_call (h : Entry p B t c us s.mem) (live : s.halted = false)
    (place : At P s.pc (initCaller s.pc)) :
    ∃ v k z, InitCall p B t c us P s v k z := by
  obtain ⟨v, front⟩ := init_placed h live place.left
  exact ⟨v, front.invoke place.right⟩

theorem zero_call (h : Raw p B t us s.mem) (live : s.halted = false)
    (place : At P s.pc (zeroCaller s.pc)) :
    ∃ v k z, ZeroCall p B t us P s v k z := by
  obtain ⟨v, front⟩ := zero_placed h live place.left
  exact ⟨v, front.invoke place.right⟩

theorem replace_call (h : Installed p B t c us s.mem) (r : Replacement p (count us) src x s.mem)
    (live : s.halted = false) (place : At P s.pc (replaceCaller s.pc)) :
    ∃ v k z, ReplaceCall p B t src x us P s v k z := by
  obtain ⟨v, front⟩ := replace_placed h r live place.left
  exact ⟨v, front.invoke place.right⟩

/-- A common bound for all three composite programs. The only exception
above the current point is the n-word interval immediately before moveBase. -/
def jointWrites (p : Config) (N n : ℕ) :=
  Finset.range 30 ∪ {256} ∪ rg p.base (p.cp N n + n - p.base) ∪ rg (p.up n) n

theorem mem_jointWrites {a : ℕ} :
    a ∈ jointWrites p N n ↔ a < 30 ∨ a = 256 ∨
      (p.base ≤ a ∧ a < p.cp N n + n) ∨ (p.up n ≤ a ∧ a < p.up n+n) := by
  simp only [jointWrites, Finset.mem_union, Finset.mem_singleton, mem_rg, Finset.mem_range]
  omega

/-- Read-only observations throughout initialization, setup and the full
correction loop. This includes arbitrary padding and unused port words. -/
structure Retained (p : Config) (m n N : ℕ) (u v : Memory) : Prop where
  bank : ∀ a, 30 ≤ a → a < 256 → v a = u a
  ports : ∀ a, 100 ≤ a → a < 120 → v a = u a
  prior : ∀ a, 257 ≤ a → a < p.base → v a = u a
  tail : ∀ a, p.cp N n+n ≤ a → a ∉ rg (p.up n) n → v a = u a
  matrix : ∀ (i : Fin m) (j : Fin n),
    v (p.matrixBase+i.val*n+j.val) = u (p.matrixBase+i.val*n+j.val)
  target : ∀ i : Fin m, v (p.targetBase+i.val) = u (p.targetBase+i.val)
  moves : ∀ a, p.moveBase ≤ a → v a = u a

namespace Space

variable (h : Space p m n N)
include h

theorem row_sub : rowWrites (p.cp N n) n ⊆ jointWrites p N n := by
  have := h.bounds
  unfold Config.desc at this
  intro a ha
  rw [mem_rowWrites] at ha
  rw [mem_jointWrites]
  omega

theorem init_sub : initWrites p N n ⊆ jointWrites p N n := by
  have := h.bounds
  unfold Config.desc at this
  intro a ha
  rw [mem_initWrites] at ha
  unfold Config.desc at ha
  rw [mem_jointWrites]
  omega

theorem zero_sub : zeroWrites p N n ⊆ jointWrites p N n :=
  Finset.union_subset h.init_sub h.row_sub

theorem caller_sub : callerWrites p.base N (p.cp N n+n) ⊆ jointWrites p N n := by
  have := h.bounds
  unfold Config.desc at this
  intro a ha
  rw [mem_callerWrites] at ha
  rw [mem_jointWrites]
  omega

theorem retained {a b : Memory} (fr : SameOutside (jointWrites p N n) a b) :
    Retained p m n N a b := by
  have low := h.high
  have := h.bounds
  have tail (i : ℕ) (hi : p.cp N n+n ≤ i) (free : i ∉ rg (p.up n) n) : b i = a i := by
    apply fr
    rw [mem_jointWrites]
    rw [mem_rg] at free
    omega
  have bank (i : ℕ) (lo : 30 ≤ i) (hi : i < 256) : b i = a i :=
    fr i (by rw [mem_jointWrites]; omega)
  refine ⟨bank, fun i lo hi => bank i (by omega) (by omega), ?_, tail, ?_, ?_, ?_⟩
  · exact fun i lo hi => fr i (by rw [mem_jointWrites]; unfold Config.desc at *; omega)
  · exact fun i j => tail _ (by have := h.matrix; omega) (h.matrixFree i j)
  · exact fun i => tail _ (by have := h.target; omega) (h.targetFree i)
  · exact fun i hi => tail i (by omega) (by rw [mem_rg]; omega)

end Space

theorem Launched.joint (r : Launched W text j E log p B t c us P s v k z)
    (sub : E ⊆ jointWrites p (count us) n) :
    WritePrefix P s (j+k) (jointWrites p (count us) n) :=
  writePrefix_mono r.writes (Finset.union_subset sub r.front.output.space.caller_sub)

theorem init_retained (r : InitCall p B t c us P s v k z) {i : ℕ} {y : State}
    (le : i ≤ initTicks n+k) (hy : y ∈ (run P i s).support) :
    Retained p m n (count us) s.mem y.mem :=
  r.next.space.retained ((r.joint r.next.space.init_sub).frame _ le y hy)

theorem zero_retained (r : ZeroCall p B t us P s v k z) {i : ℕ} {y : State}
    (le : i ≤ zeroTicks n+k) (hy : y ∈ (run P i s).support) :
    Retained p m n (count us) s.mem y.mem :=
  r.next.space.retained ((r.joint r.next.space.zero_sub).frame _ le y hy)

/-- During replacement and the following correction the entire high tail,
including the prepended zero and the saved descriptor, is protected. -/
theorem replace_retained (r : ReplaceCall p B t src x us P s v k z) {i : ℕ} {y : State}
    (le : i ≤ replaceTicks n+k) (hy : y ∈ (run P i s).support) :
    Retained p m n (count us) s.mem y.mem ∧
    (∀ a, p.cp (count us) n+n ≤ a → y.mem a = s.mem a) ∧
    ∀ a < 8, y.mem (p.desc (count us)+a) = s.mem (p.desc (count us)+a) := by
  have h := r.next.space
  have := h.bounds
  unfold Config.desc at this
  refine ⟨h.retained ((r.joint h.row_sub).frame _ le y hy), ?_, ?_⟩
  · exact fun a ha => r.writes.frame _ le y hy a (by
      rw [Finset.mem_union, mem_rowWrites, mem_callerWrites]; omega)
  · exact fun a ha => r.writes.frame _ le y hy _ (by
      rw [Finset.mem_union, mem_rowWrites, mem_callerWrites]; unfold Config.desc; omega)

#print axioms initCaller
#print axioms zeroCaller
#print axioms replaceCaller
#print axioms init_call
#print axioms zero_call
#print axioms replace_call
#print axioms init_retained
#print axioms zero_retained
#print axioms replace_retained

end CVPRelease.CorrInit
