import ExactCVP.ReleaseCorrInitLaunch

/-! # Reuse after either tag without rebuilding the static layout -/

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

/-- A caller can supply both points at entry. The second source can be
in a previous buffer, a retained input, or any other protected interval. -/
structure SavedSource (p : Config) (N src : ℕ) (x : Fin n → ℤ) (u : Memory) : Prop where
  pointer : u 108 = ↑src
  row : RowAt u src x
  free : ∀ i : Fin n, src+i.val ∉ jointWrites p N n

theorem SavedSource.prior (ptr : u 108 = ↑src) (row : RowAt u src x)
    (high : 257 ≤ src) (le : src+n ≤ p.base) (h : Space p m n N) :
    SavedSource p N src x u := by
  have := h.bounds
  unfold Config.desc at this
  exact ⟨ptr, row, fun i => by rw [mem_jointWrites]; omega⟩

theorem SavedSource.recover {w : Memory} (source : SavedSource p N src x u)
    (h : Space p m n N) (fr : SameOutside (jointWrites p N n) u w) :
    Replacement p N src x w :=
  ⟨(h.retained fr).ports 108 (by decide) (by decide) |>.trans source.pointer,
    fun i => (fr _ (source.free i)).trans (source.row i),
    fun i ha => source.free i (h.row_sub ha)⟩

/-- Fixed machine code for a complete two-call sequence. The second
invocation begins with a copy even if the first budget was exhausted. -/
def twice (pc : ℕ) : Program := initCaller pc ++ replaceCaller (pc+176)

theorem twice_length (pc : ℕ) : (twice pc).length = 322 := by
  rw [twice, List.length_append, initCaller_length, replaceCaller_length]

/-- The intermediate and final states belong to the same deterministic
run. The second correction uses only the new source for its starting point. -/
theorem run_twice (h : Entry p B t c us s.mem) (source : SavedSource p (count us) src x s.mem)
    (live : s.halted = false) (place : At P s.pc (twice s.pc)) :
    ∃ v k z w d y,
      InitCall p B t c us P s v k z ∧ ReplaceCall p B t src x us P z w d y ∧
      run P (initTicks n+k+(replaceTicks n+d)) s = PMF.pure y ∧
      WritePrefix P s (initTicks n+k+(replaceTicks n+d)) (jointWrites p (count us) n) ∧
      y.pc = s.pc + 322 ∧ y.halted = false ∧ y.mem 28 = ↑p.cap ∧
      result n (p.cp (count us) n) z.mem = (correct B t us p.cap c).1 ∧
      result n (p.cp (count us) n) y.mem = (correct B t us p.cap x).1 ∧
      y.time ≤ s.time + fee (initBits p m s.pc+6) 0 (8*n+94) +
        callTime p B t c us (s.pc+44) +
        fee (updateBits src (p.cp (count us) n) n (s.pc+176)+6) (rowWidth x) (8*n+7) +
        callTime p B t x us (s.pc+190) := by
  obtain ⟨v, k, z, first⟩ := init_call h live place.left
  have zpc : z.pc = s.pc+176 := first.pc
  have next : At P z.pc (replaceCaller z.pc) := by
    have addr := place.right
    rw [initCaller_length] at addr
    rw [zpc]
    exact addr
  have fst := first.joint h.space.init_sub
  have saved := source.recover h.space (fst.frame _ le_rfl z (by rw [first.law]; simp))
  obtain ⟨w, d, y, second⟩ := replace_call first.next saved first.second.call.live next
  refine ⟨v, k, z, w, d, y, first, second, (first.resume _).trans second.law,
    writePrefix_append first.law fst (second.joint h.space.row_sub),
    by rw [second.pc, zpc]; rfl, second.second.call.live, second.next.cap,
    first.outcome, second.outcome, ?_⟩
  have init := init_time first.front
  have start : z.time ≤ v.time + callTime p B t c us (s.pc+44) := by
    have addr : v.pc = s.pc+44 := first.front.pc
    rw [← addr]
    exact first.second.call.time
  have copy := replace_time second.front
  rw [zpc] at copy
  have endTime : y.time ≤ w.time + callTime p B t x us (s.pc+190) := by
    have addr : w.pc = s.pc+190 := by rw [second.front.pc, zpc]; rfl
    rw [← addr]
    exact second.second.call.time
  omega

#print axioms twice
#print axioms run_twice

end CVPRelease.CorrInit
