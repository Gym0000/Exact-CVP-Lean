import ExactCVP.ReleaseListHeadersLoad

/-! # A relocated direct run on a signed move prefix and unreduced grid pair -/
namespace CVPRelease.ListHeaders.Boundary

open LinftySVP.Algorithm (Memory State Program run)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open WarmClear.Boundary (install line point)
open HotSetup.Boundary (located)
open Spec (Coeff)

/-- Fixture construction only. The host may have arbitrary old workspace. -/
theorem bankAt (k : ℕ) (old : Memory) (words : ℕ → ℤ) :
    ∃ s : Memory, (∀ i < k, s i = words i) ∧ ∀ i ≥ k, s i = old i := by
  obtain ⟨s, data, fr⟩ := install old 0 (List.ofFn fun i : Fin k => words i.val)
  refine ⟨s, fun i hi => ?_, fun i hi => fr _ (by rw [mem_rg, List.length_ofFn]; omega)⟩
  simpa using data ⟨i, by rw [List.length_ofFn]; exact hi⟩

theorem first_of_last {F : ℕ} {s : Memory} (tail : Guest.Clean (F+1) s) (last : s F ≠ 0) :
    FirstClean (F+1) s := by
  intro i
  exact ⟨fun h => by by_contra! lt; exact last (h F (by omega)),
    fun hi k hk => tail k (hi.trans hk)⟩

def coldWords (old : Memory) : ℕ → ℤ
  | 212 => 282
  | 239 => 265
  | 240 | 241 => 1
  | 224 => 280
  | 152 => 6
  | 153 => 10
  | 154 => 0
  | 155 => 1
  | 220 => 8
  | 221 => 271
  | 222 => 272
  | 226 => 273
  | 227 => 275
  | 121 => 0
  | 124 => 4
  | 127 => 1
  | 105 => 2
  | i => old i

def coldArgs : Args := ⟨282,265,280,1,0,4,6,10,0,1,271,275⟩
def coldView : View := ⟨271,272,273,8⟩
def payload : List ℤ := [1,1,1,2,1,4,4,2,4,2,16,8,16,1,8,-7,13]
def moves : List (Coeff 1) := [![-7], ![13]]

theorem cold_data {s : Memory} (data : WordsAt s 265 payload) :
    Resident coldArgs coldView line point point s ∧ Edge.TableAt s 280 moves.get := by
  have fields : CVPRelease.Input.fields line point = [1,1,1,2,1,4] := by decide +kernel
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide +kernel,
    ?_, ?_, GramRAM.packed_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [fields]
    exact (WarmTargets.words_split (xs := [1,1,1,2,1,4])
      (ys := [4,2,4,2,16,8,16,1,8,-7,13])).mp data |>.1
  · intro i j
    fin_cases i
    fin_cases j
    exact (data ⟨6, by decide⟩).trans (by decide +kernel)
  · intro i
    fin_cases i
    exact (data ⟨7, by decide⟩).trans (by decide +kernel)
  · intro i j
    fin_cases i
    fin_cases j
    exact (data ⟨8, by decide⟩).trans (by decide +kernel)
  · intro i
    fin_cases i
    exact (data ⟨9, by decide⟩).trans (by decide +kernel)
  · refine ⟨?_, ?_, ?_, ?_, (data ⟨14, by decide⟩).trans (by decide +kernel), by decide +kernel⟩
    · intro i j
      fin_cases i
      fin_cases j
      exact (data ⟨10, by decide⟩).trans (by decide +kernel)
    · intro i
      fin_cases i
      exact (data ⟨11, by decide⟩).trans (by decide +kernel)
    · intro i
      fin_cases i
      exact (data ⟨12, by decide⟩).trans (by decide +kernel)
    · intro i
      fin_cases i
      exact (data ⟨13, by decide⟩).trans (by decide +kernel)
  · intro i j
    fin_cases j
    change Fin 2 at i
    fin_cases i
    · exact data ⟨15, by decide⟩
    · exact data ⟨16, by decide⟩

theorem cold_fixture (old : Memory) (tail : Guest.Clean 282 old) :
    ∃ s, Ports .direct 1 1 coldArgs s ∧ Direct coldArgs coldView s ∧
      WordsAt s 265 payload ∧ FirstClean 282 s ∧ s 105 = 2 ∧ s 257 = old 257 ∧
      s 20 = old 20 ∧ s 163 = old 163 := by
  obtain ⟨v, data, fr⟩ := install old 265 payload
  obtain ⟨s, low, high⟩ := bankAt 257 v (coldWords old)
  have saved : WordsAt s 265 payload := fun i => (high _ (by omega)).trans (data i)
  have clean : Guest.Clean 282 s := by
    intro i hi
    exact (high i (by omega)).trans ((fr _ (by
      rw [mem_rg]; change ¬(265 ≤ i ∧ i < 265+17); omega)).trans (tail _ hi))
  have last : s 281 ≠ 0 := ne_of_eq_of_ne (saved ⟨16, by decide⟩) (by decide)
  refine ⟨s, ?_, ?_, saved, first_of_last clean last, low 105 (by decide),
    (high 257 le_rfl).trans (fr 257 (by decide)), low 20 (by decide), low 163 (by decide)⟩
  · constructor <;> exact low _ (by decide)
  · exact ⟨rfl, low 222 (by decide), low 226 (by decide), low 220 (by decide)⟩

/-- The other count is two. The direct header selects just the negative
first row, passes 6 and 10 unchanged, and carries the canonical scale 8. -/
theorem cold (pre rest : Program) (old : Memory) (tail : Guest.Clean 282 old) (time peak : ℕ) :
    let P := pre ++ (code .direct pre.length ++ rest)
    ∃ x y : State, x.pc = pre.length ∧ x.time = time ∧ x.peak = peak ∧
      x.mem 105 = 2 ∧ x.mem 20 = old 20 ∧ x.mem 163 = old 163 ∧
      Delivered .direct 1 1 coldArgs coldView line point point P x y ∧
      run P 19 x = PMF.pure y ∧ y.pc = pre.length+19 ∧ y.mem 184 = 1 ∧
      prefixRows y.mem 1 = [![-7]] ∧ y.mem 171 = 6 ∧ y.mem 172 = 10 ∧
      GridArgs.ratioAt y.mem 171 = 3/5 ∧ y.mem 186 = 0 ∧ y.mem 187 = 1 ∧
      y.mem 163 = 8 ∧ y.mem 185 = 8 ∧ y.mem 257 = old 257 ∧ FirstClean 282 y.mem := by
  intro P
  obtain ⟨s, ports, extra, raw, first, total, marker, dirty, scratch⟩ := cold_fixture old tail
  obtain ⟨data, table⟩ := cold_data raw
  let x : State := ⟨pre.length,s,false,time,peak⟩
  obtain ⟨y, out, zero, one⟩ := direct (x := x) (P := P) ports extra data (by decide)
    (by decide) (by decide) (by decide) ((first 282).mpr le_rfl) rfl (located pre _ rest)
  have picked := (out.prefix_eq (us := moves) table (by decide)).1
  refine ⟨x, y, rfl, rfl, rfl, total, dirty, scratch, out, out.deterministic, out.next,
    out.header.count, picked, out.header.x, out.header.y, ?_, zero, one, out.header.gramScale,
    out.header.scoreScale, (out.kept.high 257 (by decide)).trans marker, out.kept.least first⟩
  rw [out.published.scale]
  norm_num [coldArgs]

#print axioms cold_data
#print axioms cold_fixture
#print axioms cold
end CVPRelease.ListHeaders.Boundary
