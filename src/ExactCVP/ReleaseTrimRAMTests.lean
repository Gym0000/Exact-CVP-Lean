import ExactCVP.ReleaseTrimRAMMemory

/-! Equality, non-reduced fractions, duplicated distances, negative entries,
overflow, zero exponent, empty input and zero-stride payloads. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

open Spec (Coeff Basis)
variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

theorem empty (c : Params) (f : Fin 0 → ℤ) : selected c f = [] := by
  simp [selected, survivors_eq]

theorem overflow (excess : 2^c.exp < (survivors c f).length) : selected c f = [] :=
  ite_eq_right (not_le.mpr excess)

theorem equal_cap (eq : (survivors c f).length = 2^c.exp) : selected c f = survivors c f :=
  ite_eq_left eq.le

theorem negative {p : ℕ} {A : Basis p n} {t : Fin p → ℚ} {margin : ℚ}
    {xs : List (Coeff n)} {g : Fin xs.length → ℤ}
    (h : Represents c A t margin xs g) (neg : margin < 0) : selected c g = [] := by
  have eq := h.checked_eq
  rw [CleanList.trim_negative A t neg] at eq
  simpa [CleanList.checked] using eq

theorem no_payload (l : TableLayout W c src dst u n w) (h : Input c f s) (fit : Bounds c f w)
    (rows : Rows src dst Z s) (values : FitsTable w Z) (none : selected c f = [] ∨ n = 0) :
    Runs W trimText s (ticks c f n) (footprint c f dst n) (fun y =>
      Output c src dst f Z y ∧ ∀ i < u*n, y (dst+i) = s (dst+i)) := by
  obtain ⟨y, path, result⟩ := trim_exact l h fit rows values
  refine path.runs ⟨result, ?_⟩
  intro i hi
  have high := l.dstHigh
  have dis := Finset.disjoint_right.mp l.idsOut (show dst+i ∈ rg dst (u*n) from mem_rg.mpr (by omega))
  have zero : (selected c f).length*n = 0 := by rcases none with e | e <;> simp [e]
  rw [mem_rg] at dis
  apply path.frame
  rw [footprint, writes, Finset.mem_union, mem_indexWrites, mem_gatherWrites, zero]
  omega

namespace Test

def config (a d : ℕ) (b : ℤ) : Params := ⟨a,d,2,b,2,268,273⟩
def xs : List (Coeff 2) := [![-3,7], ![1,-5], ![-2,4], ![-1,0], ![2,-6]]
noncomputable def matrix : Basis 1 2 := !![1,0]
def scores : Fin xs.length → ℤ := ![36,4,16,4,16]

theorem scaled (a d : ℕ) (b : ℤ) :
    Represents (config a d b) matrix 0 ((b : ℚ)/2) xs scores := by
  refine ⟨by norm_num [config], by norm_num [config], by simp [config], ?_⟩
  intro i
  change Fin 5 at i
  have first (j : Fin 5) : xs.get j 0 = ![-3,1,-2,-1,2] j := by fin_cases j <;> rfl
  fin_cases i <;> norm_num [config, scores, matrix, CVPBase.Distance.squared, Fin.sum_univ_two, first]

theorem boundary :
    (selected (config 2 0 6) scores).map Fin.val = [1,2,3,4] ∧
    (selected (config 1 0 0) scores).map Fin.val = [1,3] ∧
    (selected (config 0 1 5) scores).map Fin.val = [1,3] ∧
    selected (config 1 0 6) scores = [] ∧ selected (config 0 0 0) scores = [] ∧
    selected (config 2 0 (-1)) scores = [] := by decide

theorem layout (a d : ℕ) (b : ℤ) : Separated (config a d b) 258 278 xs.length 2 :=
  ⟨by norm_num [config, xs], by norm_num [config, xs], by norm_num [config, xs], by norm_num [config, xs],
    apart_disjoint (.inl (by norm_num [config, xs])),
    apart_disjoint (.inl (by norm_num [config, xs])), apart_disjoint (.inl (by norm_num [config, xs])),
    apart_disjoint (.inl (by norm_num [config, xs])), apart_disjoint (.inl (by norm_num [config, xs]))⟩

noncomputable def entry (s : Memory) (a d : ℕ) (b : ℤ) : Memory :=
  let x := (((((s.update 258 (-3)).update 259 7).update 260 1).update 261 (-5)).update 262 (-2))
  let y := ((((x.update 263 4).update 264 (-1)).update 265 0).update 266 2).update 267 (-6)
  let z := ((((y.update 268 36).update 269 4).update 270 16).update 271 4).update 272 16
  let m := ((((z.update 200 a).update 201 d).update 202 2).update 203 b).update 204 2
  let r := ((m.update 211 2).update 214 258).update 215 5
  ((r.update 216 268).update 217 273).update 218 278

theorem resident (s : Memory) (a d : ℕ) (b : ℤ) :
    Input (config a d b) scores (entry s a d b) ∧ Rows 258 278 xs.get (entry s a d b) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals try first
    | (intro i j; change Fin 5 at i; fin_cases i <;> fin_cases j)
    | (intro i; change Fin 5 at i; fin_cases i)
  all_goals norm_num [entry, Finsupp.update_apply, config, scores, xs]
  all_goals rfl

theorem signed_run (s : Memory) :
    Runs (window (config 2 0 6) 258 278 5 2 6) trimText (entry s 2 0 6)
      (ticks (config 2 0 6) scores 2) (footprint (config 2 0 6) scores 278 2) (fun y =>
        y 41 = 4 ∧ readIDs y = [1,2,3,4] ∧
        readRows 2 y = [![1,-5], ![-2,4], ![-1,0], ![2,-6]] ∧
        y 220 = 4 ∧ y 22 = 4 ∧ y 285 = -6 ∧ y 286 = s 286) := by
  obtain ⟨inp, rows⟩ := resident s 2 0 6
  have fit : Bounds (config 2 0 6) scores 6 := by
    refine ⟨?_, by decide, by decide, by decide⟩
    intro i
    change Fin 5 at i
    fin_cases i <;> decide
  have vals : FitsTable 6 xs.get := by
    intro i j
    change Fin 5 at i
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨y, path, out⟩ := trim_exact ((layout 2 0 6).layout 6) inp fit rows vals
  refine path.runs ⟨out.index.count.trans (by decide), out.ids.trans boundary.1,
    out.rows.trans ?_, out.index.ready.low.trans (by decide), out.index.ready.cap.trans (by decide),
    ?_, (path.frame 286 (by decide)).trans ?_⟩
  · rfl
  · exact out.data ⟨3,by decide⟩ 1
  · norm_num [entry, Finsupp.update_apply]

end Test

#print axioms Test.signed_run
#print axioms Test.boundary
#print axioms no_payload
end CVPRelease.TrimRAM
