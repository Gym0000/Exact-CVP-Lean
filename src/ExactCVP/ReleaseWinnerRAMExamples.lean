import ExactCVP.ReleaseWinnerRAMBoundary

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

/-! # Physical insertion and return to an arbitrary continuation -/

/-- Relocating the fragment to the end of any preceding instructions
places the actual jump destinations correctly. -/
theorem splice (before after : Prog) :
    AtPC (before ++ (program before.length ++ after)) before.length (program before.length) := by
  have h := (LinftySVP.Algorithm.Structured.At.self
    (before ++ (program before.length ++ after))).right.left
  simpa using h

namespace Boundary

/-- Keep the caller's time, peak and all background memory. -/
noncomputable def start (s : CPU) (pc : ℕ) : CPU :=
  { s with pc := pc, mem := install s.mem, halted := false }

theorem sample_cells {v : Mem}
    (h : Dictionary sampleBases sampleKeys sampleScores (List.finRange 7) v) :
    v 272 = 4 ∧ v 1000000272 = 3 ∧ v 2000000272 = -7 ∧
    v 279 = 6 ∧ v 1000000279 = 2 ∧ v 2000000279 = 0 ∧
    v 1000000271 = 7 ∧ v 2000000271 = 0 ∧ v 3000000271 = -7 := by
  have a := h 1
  have b := h 2
  have c := h 0
  change Resident sampleBases sampleScores 0 (some ⟨3,3⟩) v at a
  change Resident sampleBases sampleScores 7 (some ⟨5,2⟩) v at b
  change Resident sampleBases sampleScores 999999999 (some ⟨6,0⟩) v at c
  exact ⟨a.last, a.pair.1, a.pair.2, b.last, b.pair.1, b.pair.2, c.last, c.pair⟩

/-- The code bound is tight at return. The continuation and all of the
preceding code are arbitrary. Every table slot in use is checked. -/
theorem sample_placed (s : CPU) (before after : Prog) :
    let P := before ++ (program before.length ++ after)
    let entry := start s before.length
    ∃ z k, Placed sampleWindow sampleBases 1000000000 sampleKeys sampleScores
        (before.length+82) P entry z k ∧
      execute P k entry = PMF.pure z ∧ z.pc = before.length+82 ∧ z.halted = false ∧
      k ≤ 502 ∧ z.mem 220 = 3 ∧ readout sampleBases z.mem = [3,2,0] ∧
      z.mem 272 = 4 ∧ z.mem 1000000272 = 3 ∧ z.mem 2000000272 = -7 ∧
      z.mem 279 = 6 ∧ z.mem 1000000279 = 2 ∧ z.mem 2000000279 = 0 ∧
      z.mem 1000000271 = 7 ∧ z.mem 2000000271 = 0 ∧ z.mem 3000000271 = -7 := by
  obtain ⟨z, k, h⟩ := winnerRAM_placed (s := start s before.length) sample_layout
    (sample_input s.mem) sample_fit (by decide) rfl (splice before after) le_rfl
  have view := h.result.view
  have count := h.result.count
  rw [sample_ids] at view count
  exact ⟨z, k, h, h.path.path, h.pc, h.path.live, h.ticks_le, count, view,
    sample_cells h.result.ready.dict⟩

def shared : Bases := ⟨257,257,260,261,262,263⟩
def narrow : Window := ⟨258,266,0,by decide⟩

theorem shared_layout : Layout narrow shared 3 1 := by
  constructor
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · decide
  · decide
  · decide

/-- Three identical rows in overlapping read-only inputs. Zero is a valid
winning ID, all scores tie, and the last stamp must still be three. -/
theorem zero_tie {m : Mem} (args : Args m shared 3) (zeros : ∀ j < 3, m (257+j) = 0) :
    Runs narrow winnerRAM m 226 (writes shared (fun _ : Fin 3 => 0) 1)
      (fun v => v 220 = 1 ∧ v 260 = 3 ∧ v 261 = 0 ∧ v 262 = 0 ∧ v 263 = 0 ∧
        v 264 = m 264 ∧ v 265 = m 265) := by
  let key := fun _ : Fin 3 => (0 : ℕ)
  let score := fun _ : Fin 3 => (0 : ℤ)
  have input : Input shared key score m :=
    ⟨args, fun i => zeros _ i.isLt, fun i => zeros _ i.isLt⟩
  have fit : Fits 1 0 key score := ⟨fun _ => Nat.zero_lt_one, fun _ => Nat.zero_le _⟩
  have run := zero_width_run shared_layout input fit
  have ids : Winners.ids key score = [0] := by decide
  rw [ids] at run
  apply run.result
  rintro v _ ⟨h, _⟩
  have r := h.ready.dict 0
  change Resident shared score 0 (some ⟨2,0⟩) v at r
  have count := h.count
  have words := h.stream.ids
  have saved := h.saved
  rw [ids] at count words saved
  exact ⟨count, r.last, r.pair.1, r.pair.2, words 0 (by decide),
    saved.tail 1 (by decide) (by decide), saved.tail 2 (by decide) (by decide)⟩

#print axioms sample_cells
#print axioms sample_placed
#print axioms zero_tie

end Boundary

end CVPRelease.WinnerRAM
