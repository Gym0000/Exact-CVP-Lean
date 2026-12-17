import ExactCVP.ReleaseTurnTableLaw
import ExactCVP.ReleaseTurnTableSpace

/-! # Multiplicity and concrete execution tests -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {s u : Memory} {X c Y h N f : ℕ}

theorem Result.kinds (out : Result X c Y h N f u) :
    (read u).map Request.kind =
      List.replicate c 1 ++ [0] ++ List.replicate (c*h*N) 2 := by
  rw [out.read_eq, requests_eq]
  simp only [List.map_append, List.map_map, Function.comp_def, direct, hotAt, trial,
    List.map_const', List.length_range]
  rfl

theorem Result.one_fallback (out : Result X c Y h N f u) :
    ((read u).map Request.kind).count 0 = 1 := by
  rw [out.kinds]
  simp [List.count_replicate]

namespace Boundary

theorem empty_cold (args : Inputs X 0 Y h N s) (free : s 212 = 258) :
    ∃ u, ExactRun (window X 0 Y h N 258) text s u 24 (writes 258 1) ∧
      u 150 = 258 ∧ u 151 = 1 ∧ u 212 = 261 ∧ WordsAt u 258 [0,0,0] := by
  obtain ⟨u, path, out⟩ := exact_run (f := 258) le_rfl args free
  have data := out.table
  rw [no_cold] at data
  have size : count 0 h N = 1 := by simp [count]
  have len := out.length
  have endp := out.next
  rw [size] at len endp path
  rw [ticks_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul] at path
  exact ⟨u, path, out.base, len, endp, data⟩

theorem empty_hot (args : Inputs X c Y 0 N s) (free : s 212 = (f:ℤ)) (hf : 258 ≤ f) :
    ∃ u, ExactRun (window X c Y 0 N f) text s u (24+15*c) (writes f (c+1)) ∧
      read u = (List.range c).map (direct X) ++ [fallback] := by
  obtain ⟨u, path, out⟩ := exact_run hf args free
  refine ⟨u, ?_, out.read_eq.trans (no_hot ..)⟩
  simpa [ticks_eq, count] using path

/-- The duration for N = 0 is independent of h, even if h has millions of bits. -/
theorem empty_copies (args : Inputs X c Y h 0 s) (free : s 212 = (f:ℤ)) (hf : 258 ≤ f) :
    ∃ u, ExactRun (window X c Y h 0 f) text s u (24+15*c) (writes f (c+1)) ∧
      read u = (List.range c).map (direct X) ++ [fallback] := by
  obtain ⟨u, path, out⟩ := exact_run hf args free
  refine ⟨u, ?_, out.read_eq.trans (no_copies ..).1⟩
  simpa [ticks_eq, count] using path

/-- Cold and hot point to exactly the same two pairs. The copies of
each pair are consecutive. All thirty-three output words are checked. -/
theorem wire : encode (requests 258 2 258 2 2) =
    [1,258,0, 1,260,0, 0,0,0, 2,258,258, 2,258,258, 2,258,260, 2,258,260,
     2,260,258, 2,260,258, 2,260,260, 2,260,260] := rfl

theorem relocated (s : Memory) (time peak : ℕ) (rest : Program)
    (args : Inputs 258 2 258 2 2 s) (free : s 212 = 262)
    (data : WordsAt s 258 (GridRAM.pack [(2,4),(1,2)])) :
    let P := List.replicate 1024 (.halt : LinftySVP.Algorithm.Instr) ++ (code 1024 ++ rest)
    let x : State := ⟨1024,s,false,time,peak⟩
    ∃ z, run P 214 x = PMF.pure z ∧ z.pc = 1081 ∧ z.halted = false ∧
      z.time ≤ time+818880 ∧ z.mem 150 = 262 ∧ z.mem 151 = 11 ∧ z.mem 212 = 295 ∧
      WordsAt z.mem 258 [2,4,1,2] ∧
      WordsAt z.mem 262 [1,258,0, 1,260,0, 0,0,0, 2,258,258, 2,258,258, 2,258,260, 2,258,260,
        2,260,258, 2,260,258, 2,260,260, 2,260,260] ∧
      (∀ (D : Grid.Width → ℕ) (H : Grid.Width → Grid.Width → ℕ),
        decode z.mem D H 0 = [D (2,4),D (1,2),0,
          H (2,4) (2,4), H (2,4) (2,4), H (2,4) (1,2), H (2,4) (1,2),
          H (1,2) (2,4), H (1,2) (2,4), H (1,2) (1,2), H (1,2) (1,2)]) ∧
      ∀ fuel, run P (214+fuel) x = run P fuel z := by
  intro P x
  have here : At P 1024 (code 1024) := GridRAM.Boundary.padded 1024 _ rest
  obtain ⟨_, path, out⟩ := exact_run (f := 262) (by decide) args free
  obtain ⟨z, _, p⟩ := place (x := x) path out rfl here
  have old := (Resident.before (f := 262) data (by decide) (by decide)).keep p.path.frame
  have fee : timeBudget 11 (inputBits 258 2 258 2 2 262) (1024:ℕ).size = 818880 := by
    decide
  have paid := p.time
  change z.time ≤ time + timeBudget 11 (inputBits 258 2 258 2 2 262) (1024:ℕ).size at paid
  rw [fee] at paid
  refine ⟨z, p.law, p.pc, p.live, paid, p.out.base, p.out.length, p.out.next, old,
    ?_, ?_, p.resume⟩
  · rw [← wire]; exact p.out.table
  · intro D H
    exact p.out.decode_eq old old D H 0

/-- An output region containing negative data and an arbitrary
initial control word are valid on entry. -/
theorem dirty (s : Memory) :
    let m := (((((((((s.update 131 0).update 132 0).update 119 0).update 115 0).update 125 0
      ).update 212 258).update 258 (-9)).update 259 (-17)).update 260 (-5))
    ∃ u, ExactRun (window 0 0 0 0 0 258) text m u 24 (writes 258 1) ∧
      WordsAt u 258 [0,0,0] ∧ u 212 = 261 ∧ u 257 = s 257 := by
  intro m
  have args : Inputs 0 0 0 0 0 m := by constructor <;> simp [m, Finsupp.update_apply]
  have free : m 212 = 258 := by simp [m, Finsupp.update_apply]
  obtain ⟨u, path, _, _, next, data⟩ := empty_cold args free
  refine ⟨u, path, data, next, ?_⟩
  rw [path.frame 257 (by rw [mem_writes]; omega)]
  simp [m, Finsupp.update_apply]

/-- With equal scores, a direct result precedes the fallback. When it
loses strictly, the fallback precedes an equally good hot result. -/
theorem ties :
    let acts := FirstFold.pairPruned (fun _ : ℕ => PMF.pure 7)
      (fun _ _ : ℕ => PMF.pure 8) [0] [0] 1 0
    FirstFold.run (fun _ => 0 : ℕ → ℕ) acts = PMF.pure (some 7) ∧
      FirstFold.run (fun a => if a = 7 then 1 else 0 : ℕ → ℕ) acts = PMF.pure (some 0) := by
  intro acts
  have seq : FirstFold.seqP acts = PMF.pure [7,0,8] := by
    change FirstFold.seqP [PMF.pure 7, PMF.pure 0, PMF.pure 8] = _
    simp [FirstFold.seqP, PMF.pure_bind]
  rw [FirstFold.run, FirstFold.run, seq, PMF.pure_map, PMF.pure_map]
  exact ⟨rfl,rfl⟩

end Boundary

#print axioms Result.kinds
#print axioms Result.one_fallback
#print axioms Boundary.empty_cold
#print axioms Boundary.empty_hot
#print axioms Boundary.empty_copies
#print axioms Boundary.dirty
#print axioms Boundary.relocated
#print axioms Boundary.ties

end CVPRelease.TurnTable
