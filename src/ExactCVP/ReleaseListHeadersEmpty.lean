import ExactCVP.ReleaseListHeadersWarmTest

/-! # Contiguous placement at the empty-wire boundary -/
namespace CVPRelease.ListHeaders.Boundary

open LinftySVP.Algorithm (Memory State Program run run_add)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open HotSetup.Boundary (located)

def zeroWords (old : Memory) (K : ℕ) : ℕ → ℤ
  | 212 | 239 => 265
  | 240 | 241 | 120 | 123 | 154 => 0
  | 152 | 153 | 155 | 264 => 1
  | 105 => K
  | i => old i

def zeroCall (K : ℕ) : Call := ⟨271,K,0,0,1,1,0,1⟩

/-- The original wire consists of two zero headers at the clean boundary.
The adapters see empty scoring and packed arrays, distinct scale addresses,
and a stride of zero with any number of move rows. The host actually runs
the setup and the chosen adapter consecutively with no intervening edits. -/
theorem empty (side : Side) (K : ℕ) (pre rest : Program) (old : Memory)
    (tail : Guest.Clean 265 old) (time peak : ℕ) :
    let P := pre ++ (HotSetup.code pre.length ++ (code side.variant (pre.length+820) ++ rest))
    let ptr := atSide side 267 268
    ∃ x z y : State, ∃ k ≤ 297, x.pc = pre.length ∧ x.time = time ∧ x.peak = peak ∧
      HotSetup.Entry 265 265 (0 : Basis 0 0) 0 x.mem ∧ FirstClean 265 x.mem ∧
      z ∈ (run P k x).support ∧ run P 24 z = PMF.pure y ∧ y ∈ (run P (k+24) x).support ∧
      y.pc = pre.length+844 ∧ y.halted = false ∧ y.mem 257 = old 257 ∧
      y.mem 180 = 265 ∧ y.mem 181 = (ptr : ℤ) ∧ y.mem 182 = (ptr : ℤ) ∧
      y.mem 162 = (ptr : ℤ) ∧ y.mem 23 = (ptr : ℤ) ∧ y.mem 163 = 1 ∧ y.mem 185 = 1 ∧
      y.mem 188 = (atSide side 269 270 : ℤ) ∧ y.mem 113 = 271 ∧ FirstClean 271 y.mem ∧
      y.mem 184 = (K : ℤ) ∧ prefixRows y.mem 0 = List.replicate K (0 : Coeff 0) := by
  intro P ptr
  obtain ⟨s, reg, upper⟩ := bankAt 265 old (zeroWords old K)
  have clean : Guest.Clean 265 s := fun i hi => (upper i hi).trans (tail i hi)
  have first : FirstClean 265 s := first_of_last clean (ne_of_eq_of_ne (reg 264 (by decide)) (by
    change (1 : ℤ) ≠ 0; decide))
  let x : State := ⟨pre.length,s,false,time,peak⟩
  have e : HotSetup.Entry 265 265 (0 : Basis 0 0) 0 x.mem := by
    refine ⟨⟨reg 239 (by decide), reg 240 (by decide), reg 241 (by decide), reg 212 (by decide)⟩,
      le_rfl, le_rfl, ?_, clean⟩
    change WordsAt s 265 [0,0]
    exact wordsAt_cons.mpr ⟨clean 265 le_rfl, wordsAt_cons.mpr
      ⟨clean 266 (by decide), wordsAt_nil _ _⟩⟩
  have image : Guest.Placed P pre.length
      (HotSetup.code pre.length ++ code side.variant (pre.length+820)) := by
    unfold P
    rw [← List.append_assoc (HotSetup.code pre.length)]
    exact located pre _ rest
  obtain ⟨μ, exec, stage⟩ := HotSetup.cached_stage (P := P) (x := x) e linearIndependent_empty_type
    rfl (Compile.placed_left image)
  obtain ⟨z,k,mem,reach,le,_⟩ := exec.reaches (fun _ => false)
  have r := (stage.post _ mem).1
  have pc : z.pc = pre.length+820 := r.pc
  have site := Compile.placed_right image
  rw [HotSetup.code_length, ← pc] at site
  have saved (i : ℕ) (h : 44 ≤ i ∧ i < 200) : z.mem i = zeroWords old K i :=
    (r.kept.bank i h.1 h.2).trans (reg i (by omega))
  have scalars : Scalars (zeroCall K) z.mem :=
    ⟨r.result.ports.free, saved 105 (by decide), saved 120 (by decide), saved 123 (by decide),
     saved 152 (by decide), saved 153 (by decide), saved 154 (by decide), saved 155 (by decide),
     by change 0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (1 : ℤ); decide, r.kept.clean⟩
  obtain ⟨y, out⟩ := warm r le_rfl (fun _ _ _ => rfl) (Descriptors.refl side z.mem)
    scalars r.live site
  have bound : HotSetup.ticks true 0 0 (Spec.cvpBits (0 : Basis 0 0) 0).length = 297 := by
    rw [HotSetup.ticks_eq, WarmClear.sampled_ticks, HotSetup.extraTicks, WarmClear.Caches.both_rate]
    simp
  have one : y.mem 163 = 1 := by
    rw [out.own.actual]
    simp [CVPBase.Distance.denominator]
  have run24 := out.deterministic
  rw [side.duration] at run24
  have marker : x.mem 257 = old 257 := reg 257 (by decide)
  have addr := out.loaded
  refine ⟨x, z, y, k, le.trans_eq bound, rfl, rfl, rfl, e, first, reach, run24, ?_,
    by rw [out.next, side.duration, pc], out.live,
    (out.kept.high 257 (by decide)).trans (r.kept.marker.trans marker), out.header.wire,
    ?_, ?_, ?_, ?_, one, out.own.score.trans one, ?_, out.header.free,
    out.kept.least r.clean_iff, out.header.count, ?_⟩
  · rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨z, reach, by rw [run24]; simp⟩
  · cases side <;> exact out.header.matrix
  · cases side <;> exact out.header.target
  · cases side <;> exact out.header.columns
  · cases side <;> exact addr.1
  · cases side <;> exact out.header.cache
  · rw [out.moves]
    exact MoveStream.Boundary.zero_rows ..

#print axioms empty
end CVPRelease.ListHeaders.Boundary
