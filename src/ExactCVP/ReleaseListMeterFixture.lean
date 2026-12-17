import ExactCVP.ReleaseListMeterGrid

/-!
# Entry witnesses for the existing list program

These are mathematical test memories. The placement puts the fields
right after the cache and the first free address right after the last
movement row. Nothing in the machine text packs the test memory.
-/

namespace CVPRelease.ListMeter.Boundary

open LinftySVP.Algorithm (Memory Program State)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (mem_rg)
open RootReturn (Data)
open GramScale (columns rhs)
open DownStart.Tests (cacheBase payload clip clip_read clip_clean)
open ListSpine (Entry)

variable {m n : ℕ}

def fieldsBase (m n : ℕ) := cacheBase m n + CacheRAM.cells n

def compact (D : Data m n) : Data m n :=
  let p := fieldsBase m n
  let q := p + (Spec.basisFields D.A).length
  { D with fields := p, matrix := q, target := q+m*n, moves := q+m*n+m }

def cursor (D : Data m n) := (compact D).moves + D.us.length*n

private def regs (D : Data m n) (H : ℕ) (dirty : Memory) (i : ℕ) : ℤ :=
  if i = 113 then H else if i = 160 then m else if i = 161 then n
  else if i = 162 then 265 else if i = 163 then Twice.inputDen D.A D.t
  else if i = 165 then D.d else if i = 166 then D.a
  else if i = 171 then D.x else if i = 172 then D.y
  else if i = 180 then D.fields else if i = 181 then D.matrix
  else if i = 182 then D.target else if i = 183 then D.moves
  else if i = 184 then D.us.length else if i = 185 then CVPBase.Distance.denominator D.A D.t
  else if i = 186 then D.b else if i = 187 then D.q else if i = 188 then cacheBase m n
  else dirty i

private theorem snapshot (D : Data m n) (H : ℕ) (dirty v : Memory)
    (low : ∀ i < 265, v i = regs D H dirty i) :
    Spill.snapshot RootReturn.sources v = D.words := by
  change [v 160,v 161,v 180,v 181,v 182,v 183,v 184,v 165,v 166,v 171,v 172,
    v 185,v 186,v 187] = _
  simp (disch := decide) only [low]
  rfl

private theorem cache_data (D : Data m n) {v : Memory}
    (raw : WordsAt v 265 (payload (columns D.A D.t) (rhs D.A D.t) (Twice.inputDen D.A D.t))) :
    GramRAM.Packed v 265 (columns D.A D.t) (rhs D.A D.t) ∧
    CacheRAM.Materialized (cacheBase m n) (LevelReuse.prepare D.A D.t) v := by
  rw [payload,ShearRAM.words_append,ShearRAM.words_append,List.length_append,
    ShearRAM.matrix_length,List.length_ofFn,← Nat.succ_mul] at raw
  exact ⟨GramRAM.packed_iff.mpr ⟨Edge.tableAt_iff_words.mpr raw.1.1,
    Edge.rowAt_iff_words.mpr raw.1.2⟩,AdjCheck.of_words (CacheRAM.wire_den D.A D.t).1 raw.2⟩

/-- Nonvacuity for every admissible rank, matrix and signed margin,
including empty movement lists and arbitrarily large movement entries. -/
theorem fixture (D : Data m n) (ind : LinearIndependent ℚ D.A.col) (hn : 0 < n)
    (split : 15*D.d ≤ n) (pair : 0 < D.x ∧ 0 < D.y) (den : 0 < D.q)
    (pc clock peak : ℕ) (dirty : Memory) :
    ∃ s, s.pc = pc ∧ s.time = clock ∧ s.peak = peak ∧
      s.mem 148 = dirty 148 ∧ s.mem 205 = dirty 205 ∧ s.mem 217 = dirty 217 ∧
      s.mem 257 = dirty 257 ∧ Entry (compact D) (cursor D) 265 (cacheBase m n) s := by
  let H := cursor D
  let C := compact D
  let z := clip 265 (regs C H dirty)
  let gram := payload (columns D.A D.t) (rhs D.A D.t) (Twice.inputDen D.A D.t)
  let rest := Spec.basisFields D.A ++ (List.ofFn (CorrSpace.flatX D.A D.t) ++
    (List.ofFn (ScoreRAM.clearedV D.A D.t) ++ List.ofFn (CorrSpace.flatMoves D.us)))
  have first : 265 + gram.length = fieldsBase m n := by
    apply Nat.add_right_cancel (m:=14)
    exact DownStart.Tests.payload_length ..
  have finish : 265 + (gram ++ rest).length = H := by
    rw [List.length_append, ← Nat.add_assoc,first]
    simp only [rest,List.length_append,List.length_ofFn,H,cursor,compact,Nat.add_assoc]
  have start : 265 ≤ fieldsBase m n := first ▸ Nat.le_add_right 265 gram.length
  have room : fieldsBase m n ≤ H := by unfold H cursor compact; dsimp; omega
  obtain ⟨v,pack,frame⟩ := CorrSpace.supply_words z 265 (gram ++ rest)
  have low (i : ℕ) (hi : i < 265) : v i = regs C H dirty i :=
    (frame i (by rw [mem_rg];omega)).trans (clip_read hi _)
  have clean : Guest.Clean H v := by
    intro i hi
    exact (frame i (by rw [mem_rg];omega)).trans (clip_clean 265 _ i (by omega))
  obtain ⟨raw,src⟩ := ShearRAM.words_append.mp pack
  obtain ⟨packed,mat⟩ := cache_data D raw
  rw [first] at src
  simp only [rest,ShearRAM.words_append,List.length_ofFn] at src
  obtain ⟨fields,matrix,target,moves⟩ := src
  have io : RootReturn.Inputs C H v := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,le_rfl,fields,
      Edge.tableAt_iff_flat.mpr (Edge.rowAt_iff_words.mpr matrix),Edge.rowAt_iff_words.mpr target,
      CorrSpace.rows_flat.mpr (Edge.rowAt_iff_words.mpr moves),pair,den⟩
    all_goals simp only [C,compact,H,cursor]; omega
  have lay : LayerCache.Layout 265 H m n :=
    ⟨le_rfl,(show cacheBase m n ≤ fieldsBase m n from Nat.le_add_right ..).trans room⟩
  let s : State := ⟨pc,v,false,clock,peak⟩
  refine ⟨s,rfl,rfl,rfl,low 148 (by decide),low 205 (by decide),low 217 (by decide),
    low 257 (by decide),⟨io,snapshot C H dirty v low,low 113 (by decide),clean,rfl⟩,
    ind,hn,split,lay,Nat.le_add_right ..,room,low 162 (by decide),
    low 163 (by decide),low 188 (by decide),packed,mat⟩

#print axioms snapshot
#print axioms cache_data
#print axioms fixture

end CVPRelease.ListMeter.Boundary
