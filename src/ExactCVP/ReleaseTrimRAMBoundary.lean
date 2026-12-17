import ExactCVP.ReleaseTrimRAMContract
import ExactCVP.ReleaseTrimRAMTests

/-! Executions at the boundaries. In particular a failing count does not
cause a single indirect load or store in the gather. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)
open Edge (Observed Log loopLog loopLog_length)
open Chunks (Access Follows indirect blockLog)
open LinftySVP.Algorithm.Structured (At fragment)
open RSA.Machine.Primitives

open ScoreRAM (stores)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

theorem empty_run {f : Fin 0 → ℤ} {Z : IntTable 0 n}
    (l : TableLayout W c src dst 0 n w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) :
    Runs W trimText s (28 + 5*c.exp) (footprint c f dst n) (fun y =>
      y 41 = 0 ∧ y 220 = 0 ∧ y 22 = ((2^c.exp : ℕ) : ℤ) ∧ readIDs y = [] ∧ readRows n y = []) ∧
    Observed trimText s (trimLog c src dst f Z) ∧
    ∀ event ∈ trimLog c src dst f Z, event = none := by
  have values : FitsTable w Z := fun i => Fin.elim0 i
  obtain ⟨y, path, out⟩ := trim_exact l h fit rows values
  have raw : survivors c f = [] := by simp [survivors_eq]
  have zero : ticks c f n = 28 + 5*c.exp := by
    simp [ticks, filterTicks, indexTicks, minTicks, powerTicks, scanTicks, cutTicks, gatherTicks,
      empty, raw]
    omega
  rw [← zero]
  refine ⟨path.runs ⟨?_, ?_, out.index.ready.cap, ?_, ?_⟩, trim_accesses l h fit rows values, ?_⟩
  · simp [out.index.count, empty]
  · simp [out.index.ready.low, minimum]
  · simp [out.ids, empty]
  · simp [out.rows, empty]
  · simp [trimLog, indexLog, minimumLog, scanLog, loopLog, gatherLog, empty]
    rintro a (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> exact h

theorem zero_stride {Z : IntTable u 0}
    (l : TableLayout W c src dst u 0 w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) :
    Runs W trimText s (filterTicks c f + 5) (footprint c f dst 0) (fun y =>
      readIDs y = (selected c f).map Fin.val ∧ (readRows 0 y).length = (selected c f).length) ∧
    gatherLog c src dst Z (selected c f) = [none,none,none,none,none] := by
  have vals : FitsTable w Z := fun _ j => Fin.elim0 j
  obtain ⟨_, path, out⟩ := trim_exact l h fit rows vals
  have eq : ticks c f 0 = filterTicks c f + 5 := by simp [ticks, gatherTicks]
  rw [← eq]
  exact ⟨path.runs ⟨out.ids, by rw [out.rows, List.length_map]⟩,
    by simp [gatherLog, loopLog]⟩

namespace Test

theorem all_configs (s : Memory) (a d : ℕ) (b : ℤ) :
    ∃ y, Certificate (config a d b) 258 278 (6+bits b) matrix 0 ((b : ℚ)/2) xs scores
      (entry s a d b) y := by
  obtain ⟨h, rows⟩ := resident s a d b
  have six : 6 ≤ 6+bits b := Nat.le_add_right ..
  have data : Fits 6 scores := by
    intro i
    change Fin 5 at i
    fin_cases i <;> decide
  have vals : FitsTable 6 xs.get := by
    intro i j
    change Fin 5 at i
    fin_cases i <;> fin_cases j <;> decide
  have two : bits (2 : ℤ) ≤ 6+bits b := (show bits (2 : ℤ) ≤ 6 by decide).trans six
  exact trim_correct (layout a d b) h
    ⟨fun i => (data i).trans six, two, Nat.le_add_left .., two⟩ rows
    (fun i j => (vals i j).trans six) (scaled a d b)

/-- Four successes against a cap of one. The raw ID cells are committed,
the dense payload is empty and its first cell retains its arbitrary value. -/
theorem overflow_run (s : Memory) :
    ∃ y, ExactRun (window (config 0 0 6) 258 278 5 2 (6+bits 6)) trimText
      (entry s 0 0 6) y 150 (footprint (config 0 0 6) scores 278 2) ∧
      y 22 = 1 ∧ y 46 = 3 ∧ y 41 = 0 ∧ readRows 2 y = [] ∧
      y 273 = 1 ∧ y 276 = 4 ∧ y 278 = s 278 ∧
      stores (trimLog (config 0 0 6) 258 278 scores xs.get) =
        [(273,1),(274,2),(275,3),(276,4)] := by
  obtain ⟨y, cert⟩ := all_configs s 0 0 6
  have ix := cert.result.physical.index
  have diff : y 46 = 3 := ix.diff.trans (by decide)
  have fail := (cert.result.cutoff (scaled ..)).1 (by omega)
  refine ⟨y, cert.path, ix.ready.cap.trans (by decide), diff, fail.1, fail.2.2,
    ix.raw 0 (by decide), ix.raw 3 (by decide), (cert.path.frame 278 (by decide)).trans ?_,
    cert.order.trans ?_⟩
  · norm_num [entry, Finsupp.update_apply]
  · rfl

theorem negative_run (s : Memory) :
    ∃ y, ExactRun (window (config 0 0 (-1)) 258 278 5 2 (6+bits (-1))) trimText
      (entry s 0 0 (-1)) y 151 (footprint (config 0 0 (-1)) scores 278 2) ∧
      y 41 = 0 ∧ readIDs y = [] ∧ readRows 2 y = [] ∧
      stores (trimLog (config 0 0 (-1)) 258 278 scores xs.get) = [] := by
  obtain ⟨y, cert⟩ := all_configs s 0 0 (-1)
  have out := cert.result.physical
  exact ⟨y, cert.path, out.index.count.trans (by decide),
    out.ids.trans (by decide), out.rows.trans rfl, cert.order.trans rfl⟩

/-- The nonzero d term causes 18 real doublings, even for five rows. -/
theorem doubling_run (s : Memory) :
    ∃ y, ExactRun (window (config 0 1 5) 258 278 5 2 (6+bits 5)) trimText
      (entry s 0 1 5) y 305 (footprint (config 0 1 5) scores 278 2) ∧
      y 22 = 262144 ∧ y 41 = 2 ∧ readIDs y = [1,3] ∧ readRows 2 y = [![1,-5], ![-1,0]] := by
  obtain ⟨y, cert⟩ := all_configs s 0 1 5
  have out := cert.result.physical
  exact ⟨y, cert.path, out.index.ready.cap.trans (by decide), out.index.count.trans (by decide),
    out.ids.trans boundary.2.2.1, out.rows.trans rfl⟩

end Test

#print axioms empty_run
#print axioms zero_stride
#print axioms Test.overflow_run
#print axioms Test.negative_run
#print axioms Test.doubling_run
end CVPRelease.TrimRAM
