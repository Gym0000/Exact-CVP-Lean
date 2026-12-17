import ExactCVP.ReleaseListHeadersEmpty

/-! # Minimal direct frontier and unequal rectangular warm scales -/
namespace CVPRelease.ListHeaders.Boundary

open LinftySVP.Algorithm (Memory State Program run)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open HotSetup.Boundary (located fixture)
open CVPBase.Distance (denominator)

def smallest (old : Memory) (k : ℕ) : ℕ → ℤ
  | 212 | 239 | 224 | 221 | 222 | 226 => 265
  | 227 => 264
  | 240 | 241 | 121 | 124 | 127 | 154 => 0
  | 152 => (2:ℤ)^k
  | 153 | 155 | 220 | 264 => 1
  | i => old i

def minimalArgs (k : ℕ) : Args := ⟨265,265,265,0,0,0,2^k,1,0,1,265,264⟩

/-- The empty cache has exactly one positive word, at 264. All empty
arrays can alias the frontier, even with arbitrarily wide raw scales. -/
theorem minimum (k : ℕ) (old : Memory) (clean : Guest.Clean 265 old) (pre rest : Program) :
    let P := pre ++ (code .direct pre.length ++ rest)
    ∃ x y : State, FirstClean 265 x.mem ∧ x.pc = pre.length ∧
      Delivered .direct 0 0 (minimalArgs k) ⟨265,265,265,1⟩ 0 0 0 P x y ∧
      y.mem 113 = 265 ∧ y.mem 171 = (2:ℤ)^k ∧ y.mem 172 = 1 ∧
      y.mem 184 = 0 ∧ y.mem 188 = 264 ∧ FirstClean 265 y.mem := by
  intro P
  obtain ⟨s, low, high⟩ := bankAt 265 old (smallest old k)
  have tail : Guest.Clean 265 s := fun i hi => (high i hi).trans (clean i hi)
  have last : s 264 = 1 := low 264 (by decide)
  have least := first_of_last tail (ne_of_eq_of_ne last (by decide))
  have ports : Ports .direct 0 0 (minimalArgs k) s := by
    constructor <;> exact low _ (by decide)
  let d : View := ⟨265,265,265,1⟩
  have src : Direct (minimalArgs k) d s :=
    ⟨rfl, low 222 (by decide), low 226 (by decide), low 220 (by decide)⟩
  have data : Resident (minimalArgs k) d (0 : Basis 0 0) 0 0 s := by
    have ht : 257 ≤ 265 := by decide
    refine ⟨ht, ht, ht, ht, (by decide : 257 ≤ 264), ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ _ i => Fin.elim0 i, ?_⟩
    · change WordsAt s 265 [0,0]
      exact wordsAt_cons.mpr ⟨tail 265 le_rfl, wordsAt_cons.mpr
        ⟨tail 266 (by decide), wordsAt_nil _ _⟩⟩
    · change 1 = denominator (0 : Basis 0 0) 0
      decide +kernel
    · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, last.trans ?_, ?_⟩ <;> decide +kernel
  let x : State := ⟨pre.length,s,false,0,0⟩
  obtain ⟨y, out, _⟩ := direct (x := x) (P := P) ports src data (by decide : 257 ≤ 265)
    (show 0 < (2:ℕ)^k ∧ 0 < (1:ℕ) from ⟨by positivity, by decide⟩) ⟨rfl,rfl⟩ le_rfl tail rfl
    (located pre _ rest)
  have scale : y.mem 171 = ((2^k : ℕ) : ℤ) := out.header.x
  rw [Nat.cast_pow, Nat.cast_ofNat] at scale
  exact ⟨x, y, least, rfl, out, out.header.free, scale, out.header.y, out.header.count,
    out.header.cache, out.kept.least least⟩

namespace Rectangle


open BasisGrid.Boundary.Rectangular (target full)

def call : Call := ⟨360,0,0,2,17,23,0,1⟩
def tag : TapeRAM.Tape 1 := fun _ => true

theorem scales (side : Side) :
    denominator GridRAM.Boundary.sample target = 72 ∧
    denominator GridRAM.Boundary.sample (side.query GridRAM.Boundary.sample target tag) =
      atSide side 576 32 := by
  cases side <;> constructor <;> decide +kernel

/-- The signed 2-by-1 wire has scale 72. Neither shifted denominator
is 72. The score target is two words after the matrix and the packed
columns start four words after it. -/
theorem rectangle (side : Side) (pre rest : Program) :
    let B := GridRAM.Boundary.sample
    let P := pre ++ (HotSetup.code pre.length ++ (code side.variant (pre.length+820) ++ rest))
    ∃ x z y : State, ∃ k, HotSetup.Entry 265 300 B target x.mem ∧ z ∈ (run P k x).support ∧
      run P 24 z = PMF.pure y ∧ Readback B target (side.query B target tag) y.mem ∧
      y.mem 180 = 265 ∧ y.mem 181 = (atSide side 320 337 : ℤ) ∧
      y.mem 182 = (atSide side 322 339 : ℤ) ∧ y.mem 162 = (atSide side 324 341 : ℤ) ∧
      y.mem 188 = (atSide side 350 355 : ℤ) ∧ y.mem 163 = (atSide side 576 32 : ℤ) ∧
      y.mem 185 ≠ (denominator B target : ℤ) ∧ FirstClean 360 y.mem := by
  intro B P
  let regs : ℕ → ℤ := fun i =>
    if i = 123 then 2 else if i = 152 then 17 else if i = 153 then 23 else if i = 155 then 1 else 0
  obtain ⟨s, src, top, _, _⟩ := fixture B target 0 300 (by decide)
  have e : HotSetup.Entry 265 300 B target s :=
    ⟨src.toPorts, src.high, by decide, src.wire,
      fun i hi => top i hi⟩
  obtain ⟨v, before, after⟩ := bankAt 200 s regs
  let x : State := ⟨pre.length,v,false,0,0⟩
  have entry : HotSetup.Entry 265 300 B target x.mem := by
    refine ⟨⟨(after _ (by decide)).trans e.base, (after _ (by decide)).trans e.cols,
      (after _ (by decide)).trans e.rows, (after _ (by decide)).trans e.free⟩,
      e.high, e.room, fun i => (after _ (by omega)).trans (e.wire i),
      fun i hi => (after _ (by omega)).trans (e.clean i hi)⟩
  have here : Guest.Placed P pre.length
      (HotSetup.code pre.length ++ code side.variant (pre.length+820)) := by
    unfold P
    rw [← List.append_assoc (HotSetup.code pre.length)]
    exact located pre _ rest
  obtain ⟨μ, exec, stage⟩ := HotSetup.cached_stage (P := P) (x := x) entry full rfl
    (Compile.placed_left here)
  obtain ⟨z, k, mem, reach, _⟩ := exec.reaches tag
  have r := (stage.post _ mem).1
  have pc : z.pc = pre.length+820 := r.pc
  have site := Compile.placed_right here
  rw [HotSetup.code_length, ← pc] at site
  have saved (i : ℕ) (h : 44 ≤ i ∧ i < 200) : z.mem i = regs i :=
    (r.kept.bank i h.1 h.2).trans (before i h.2)
  have args : Scalars call z.mem :=
    ⟨r.result.ports.free, saved 105 (by decide), saved 120 (by decide), saved 123 (by decide),
      saved 152 (by decide), saved 153 (by decide), saved 154 (by decide), saved 155 (by decide),
      by decide, r.kept.clean⟩
  obtain ⟨y, out⟩ := warm r (by decide) (fun _ _ _ => rfl) (Descriptors.refl side z.mem)
    args r.live site
  have D : y.mem 163 = (atSide side 576 32 : ℤ) :=
    out.own.actual.trans (congrArg Nat.cast (scales side).2)
  refine ⟨x, z, y, k, entry, reach, side.duration ▸ out.deterministic,
    out.published.data, out.header.wire, ?_, ?_, ?_, ?_, D, ?_, out.kept.least r.clean_iff⟩
  · cases side <;> exact out.header.matrix
  · cases side <;> exact out.header.target
  · cases side <;> exact out.header.columns
  · cases side <;> exact out.header.cache
  · rw [out.own.score, D, show denominator B target = 72 from (scales side).1]
    cases side <;> decide

end Rectangle

#print axioms minimum
#print axioms Rectangle.scales
#print axioms Rectangle.rectangle
end CVPRelease.ListHeaders.Boundary
