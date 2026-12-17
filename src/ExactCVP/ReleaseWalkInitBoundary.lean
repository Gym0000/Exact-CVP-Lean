import ExactCVP.ReleaseWalkInitAdaptive

/-!
# Boundary checks on the physical interface

A signed singleton has minimum height. All unused low registers and the
entire tape are dirty. The three input cells and fourteen tape cells are
adjacent and the tape ends exactly at the bank. The first instruction
after the initializer overwrites the multiplier.
-/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

namespace Boundary

def A : Edge 1 := fun _ _ => -9
def B : Edge 1 := fun _ _ => 17
def C : Edge 1 := fun _ _ => -2

def words (i : ℕ) : ℤ :=
  if i = 200 then 261 else if i = 204 then 257 else
  if i = 210 then 1 else if i = 211 then 2 else
  if i = 212 then 258 else if i = 213 then 400 else
  if i = 214 then 16 else if i = 220 then 275 else
  if i = 240 then 1 else if 258 ≤ i ∧ i < 261 then 0 else -19

noncomputable def memory : Memory :=
  Finsupp.onFinset (Finset.range 275) (fun i => if i < 275 then words i else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra bad; simp [bad] at hi)

noncomputable def start : State := { init memory with pc := 3, time := 117 }

def host : Program := [.halt, .halt, .halt] ++ code 3 ++ [.const 215 (-17)]

theorem placed : At host start.pc (code start.pc) := by
  change At host 3 (code 3)
  intro i hi
  have bound : i < 82 := by rwa [code_length] at hi
  rw [host, List.getElem?_append_left (by simp [code_length]; omega),
    List.getElem?_append_right (by simp)]
  simp

theorem height_one : height (encode A B C) = 1 := rfl

theorem contents (i : ℕ) : start.mem i = if i < 275 then words i else 0 :=
  rfl

theorem dirty :
    start.mem 20 = -19 ∧ start.mem 21 = -19 ∧ start.mem 202 = -19 ∧ start.mem 203 = -19 ∧
    start.mem 215 = -19 ∧ start.mem 218 = -19 ∧ start.mem 219 = -19 ∧
    start.mem 242 = -19 ∧ start.mem 255 = -19 ∧ start.mem 256 = -19 ∧
    ∀ i ∈ rg 261 14, start.mem i = -19 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  rw [mem_rg] at hi
  rw [contents, ite_eq_left (by omega)]
  simp only [words]
  split_ifs <;> omega

theorem resident : Input start.mem (encode A B C) 258 400 261 257 275 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_, by decide, by decide,
    by rw [height_one]; decide, Or.inl le_rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    all_goals
      intro i j
      have hi : i = 0 := Subsingleton.elim ..
      have hj : j = 0 := Subsingleton.elim ..
      subst i
      subst j
      rfl
  · intro i hi
    rw [contents, ite_eq_right (by omega)]

theorem values :
    padSize 1 1 = 2 ∧ Walk.multiplierBits 1 1 = 14 ∧ ticks 1 1 = 296 ∧
    Vote.repetitions (Signed.precision 1) = 208 := by decide

/-- A support witness at both ends of the 14-bit interval. At 296
steps the first query can use the multiplier. One tick later it is gone. -/
theorem ticket (r : Fin 16384) :
    ∃ z ∈ (run host 296 start).support,
      z.pc = 85 ∧ z.halted = false ∧ z.mem 215 = (r.val : ℤ) ∧
      z.mem 241 = 0 ∧ z.mem 242 = 1 ∧ z.mem 244 = 0 ∧ z.mem 255 = 0 ∧
      z.mem 218 = 208 ∧ z.mem 219 = 257 ∧ z.mem 204 = 257 ∧ z.mem 220 = 275 ∧
      z.mem 250 = -19 ∧ Guest.Clean 275 z.mem ∧
      run host 1 z = PMF.pure (constState z 215 (-17)) := by
  obtain ⟨ret, e⟩ := WalkInit.execute resident (by rfl) placed
  have done := e.returned r
  have post := done.post
  have pc : (ret r).pc = 85 := done.pc
  refine ⟨ret r, e.call.physical (numberLaw_mem r), pc, done.live, post.word,
    post.cursor.level, post.cursor.scale, post.cursor.test, post.cursor.phase, post.rounds,
    post.wire, post.input.header, post.input.bank, ?_, post.input.clean, ?_⟩
  · exact (done.same 250 (by rw [mem_writes]; omega)).trans rfl
  · rw [run_one]
    apply step_const _ _ _ _ done.live
    rw [pc, host, List.getElem?_append_right (by simp [code_length])]
    simp [code_length]

theorem extremes :
    (∃ z ∈ (run host 296 start).support, z.mem 215 = 0) ∧
    (∃ z ∈ (run host 296 start).support, z.mem 215 = 16383) := by
  obtain ⟨z, hz, _, _, lo, _⟩ := ticket ⟨0, by decide⟩
  obtain ⟨v, hv, _, _, hi, _⟩ := ticket ⟨16383, by decide⟩
  exact ⟨⟨z, hz, lo⟩, ⟨v, hv, hi⟩⟩

/-- Check the exact support of the write interval in both layout orders. -/
theorem adjacent :
    260 ∉ writes 261 1 1 ∧ 261 ∈ writes 261 1 1 ∧ 274 ∈ writes 261 1 1 ∧
    275 ∉ writes 261 1 1 ∧
    258 ∈ writes 258 1 1 ∧ 271 ∈ writes 258 1 1 ∧ 272 ∉ writes 258 1 1 ∧
    204 ∉ writes 258 1 1 ∧ 220 ∉ writes 258 1 1 ∧ 240 ∉ writes 258 1 1 := by
  simp only [mem_writes, show Walk.multiplierBits 1 1 = 14 from rfl]
  omega

/-- Precision jumps at a power of two. Padding grows only after the tie. -/
theorem power_edges :
    (Vote.repetitions (Signed.precision 7), Vote.repetitions (Signed.precision 8),
      Vote.repetitions (Signed.precision 9)) = (240, 256, 256) ∧
    (Walk.multiplierBits 8 7, Walk.multiplierBits 8 8, Walk.multiplierBits 8 9) =
      (40, 41, 52) ∧
    ((2 : ℤ)^(7+3) / 16, (2 : ℤ)^(8+3) / 16, (2 : ℤ)^(9+3) / 16) = (64, 128, 256) := by
  decide

/-- An actual site that inspects the next PC, decoded cursor, vote
registers and clean bank. Its later connector budgets are irrelevant here. -/
def site : WalkState.Site where
  program := host
  writes := writes 261 1 1
  budget := ⟨⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩
  base := 258
  dst := 400
  atNode r c z := z.pc = 85 ∧ WalkState.State.read z.mem = c ∧
    z.mem 215 = (r : ℤ) ∧ z.mem 218 = 208 ∧ z.mem 219 = 257 ∧ Guest.Clean 275 z.mem
  atReturn _ := True

theorem site_initial :
    Adaptive.Initial (site.signed (by decide) A B C) (Walk.signedTrial (by decide) A B C)
      start (charge 1 1 257 275 3) (law host start 1 1) := by
  have wf : WellFormed start := init_wellFormed memory
  have accept : Accepts site start (encode A B C) 261 257 275 := by
    apply accepts_of_post
    intro r z pc post
    exact ⟨pc, post.cursor.read, post.word, post.rounds, post.wire, post.input.clean⟩
  exact WalkInit.initial (L := site) (by decide) A B C resident rfl wf placed
    Finset.subset_union_left accept

end Boundary

#print axioms Boundary.host
#print axioms Boundary.dirty
#print axioms Boundary.resident
#print axioms Boundary.ticket
#print axioms Boundary.extremes
#print axioms Boundary.adjacent
#print axioms Boundary.power_edges
#print axioms Boundary.site_initial

end CVPRelease.WalkInit
