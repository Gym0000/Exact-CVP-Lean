import ExactCVP.ReleaseListHeadersDirectTest

/-!
# The two private denominators on the same sampled wire

The actual cached hot setup runs first. Two more cells are allocated,
and the other side's pointers, the original scale register and the shift
pointer are invalidated before each separate adapter test.
-/
namespace CVPRelease.ListHeaders.Boundary

open LinftySVP.Algorithm (Memory State Program run)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open WarmClear.Boundary (install line point line_rank line_queries)
open HotSetup.Boundary (located fixture)
open HotSetup (Ready)
open TapeRAM (Tape)
open CVPBase.Distance (denominator)
open Spec (cvpBits)

def sample : Call := ⟨340,2,0,4,6,10,-5,9⟩

def later (side : Side) (s : Memory) : ℕ → ℤ
  | 212 => 340
  | 105 => 2
  | 120 => 0
  | 123 => 4
  | 152 => 6
  | 153 => 10
  | 154 => -5
  | 155 => 9
  | 218 => -1
  | 220 => -97
  | 219 => match side with | .left => s 219 | .right => -1
  | 233 => match side with | .left => s 233 | .right => -1
  | 232 => match side with | .left => -1 | .right => s 232
  | 234 => match side with | .left => -1 | .right => s 234
  | 257 => -42
  | i => s i

def other : Side → Side
  | .left => .right
  | .right => .left

structure Gap (side : Side) (z s : Memory) : Prop where
  old : Retained 338 z s
  desc : Descriptors side z s
  call : Scalars sample s
  first : FirstClean 340 s
  unrelated : s 218 = -1 ∧ s 220 = -97 ∧
    s (slots (other side).variant).base.val = -1 ∧ s (slots (other side).variant).cache.val = -1
  marker : s 257 = -42
  extra : s 338 = -711 ∧ s 339 = 123

theorem allocate (side : Side) (z : Memory) (clean : Guest.Clean 338 z) :
    ∃ s, Gap side z s := by
  obtain ⟨v, data, fr⟩ := install z 338 [-711,123]
  obtain ⟨s, low, high⟩ := bankAt 265 v (later side z)
  have same (i : ℕ) (hi : i < 338 ∨ 340 ≤ i) : v i = z i :=
    fr _ (by rw [mem_rg]; change ¬ (338 ≤ i ∧ i < 338+2); omega)
  have tail : Guest.Clean 340 s := fun i hi =>
    (high _ (by omega)).trans ((same i (.inr hi)).trans (clean i (by omega)))
  have last : s 339 = 123 := (high 339 (by decide)).trans (data 1)
  refine ⟨s, fun i l h => (high i l).trans (same i (.inl h)), ?_, ?_,
    first_of_last tail (ne_of_eq_of_ne last (by decide)), ?_, low 257 (by decide),
    (high 338 (by decide)).trans (data 0), last⟩
  · cases side <;> constructor <;> exact low _ (by decide)
  · exact ⟨low 212 (by decide), low 105 (by decide), low 120 (by decide), low 123 (by decide),
      low 152 (by decide), low 153 (by decide), low 154 (by decide), low 155 (by decide),
      by decide, tail⟩
  · cases side <;> exact ⟨low 218 (by decide), low 220 (by decide), low _ (by decide),
      low _ (by decide)⟩

def scale (side : Side) (bit : Bool) : ℕ :=
  match side with
  | .left => if bit then 2 else 8
  | .right => if bit then 8 else 2

theorem scale_value (side : Side) (bit : Bool) :
    denominator line (side.query line point (fun _ => bit)) = scale side bit := by
  cases side <;> simp only [Side.query, line_queries] <;> cases bit <;> decide +kernel

theorem unequal (bit : Bool) : scale .left bit ≠ scale .right bit := by cases bit <;> decide

def atSide (side : Side) (l r : ℕ) : ℕ :=
  match side with
  | .left => l
  | .right => r

structure CheckedSide (side : Side) (bit : Bool) (P : Program) (u y : State) : Prop where
  path : run P 24 u = PMF.pure y
  next : y.pc = u.pc+24
  load : LoadTrace P u y (atSide side 316 325) (scale side bit)
  shared : y.mem 180 = 265 ∧ WordsAt y.mem 265 (Spec.basisFields line)
  base : y.mem 181 = (atSide side 312 321 : ℤ)
  target : y.mem 182 = (atSide side 313 322 : ℤ)
  packed : y.mem 162 = (atSide side 314 323 : ℤ)
  cache : y.mem 188 = (atSide side 328 333 : ℤ)
  own : y.mem 163 = (scale side bit : ℤ) ∧ y.mem 185 = (scale side bit : ℤ)
  data : Readback line point (side.query line point (fun _ => bit)) y.mem
  raw : y.mem 171 = 6 ∧ y.mem 172 = 10 ∧ y.mem 186 = -5 ∧ y.mem 187 = 9
  extra : y.mem 257 = -42 ∧ y.mem 338 = -711 ∧ y.mem 339 = 123
  frontier : y.mem 113 = 340 ∧ FirstClean 340 y.mem

variable {x z u : State} {P : Program} {side : Side} {bit : Bool} {b : ℕ}

theorem checked_side (r : Ready true x 265 300 b line point (fun _ => bit) z)
    (gap : Gap side z.mem u.mem) (live : u.halted = false)
    (site : Guest.Placed P u.pc (code side.variant u.pc)) :
    ∃ y, CheckedSide side bit P u y := by
  obtain ⟨y, out, trace⟩ := warm_trace r (by decide) gap.old gap.desc gap.call live site
  have h := out.header
  have restore := out.kept.high
  have D := out.own.actual.trans (congrArg Nat.cast (scale_value side bit))
  have base : y.mem 180 = 265 := h.wire
  have fields := out.published.data.fields
  rw [base, show (265 : ℤ).toNat = 265 from rfl] at fields
  rw [scale_value] at trace
  refine ⟨y, side.duration ▸ out.deterministic, by rw [out.next, side.duration],
    ?_, ⟨base, fields⟩, ?_, ?_, ?_, ?_, ⟨D, out.own.score.trans D⟩,
    out.published.data, ⟨h.x, h.y, h.b, h.q⟩,
    ⟨(restore 257 (by decide)).trans gap.marker, (restore 338 (by decide)).trans gap.extra.1,
      (restore 339 (by decide)).trans gap.extra.2⟩, h.free, out.kept.least gap.first⟩
  · cases side <;> exact trace
  · cases side <;> exact h.matrix
  · cases side <;> exact h.target
  · cases side <;> exact h.columns
  · cases side <;> exact h.cache

/-- Both bits are supported by actual hot setup at the same placement.
Each side then runs in its own host with arbitrary earlier and later text. -/
theorem both (pre rest : Program) (old : Memory) (clean : Guest.Clean 300 old)
    (time peak : ℕ) :
    let P := pre ++ (HotSetup.code pre.length ++ rest)
    ∃ x : State, HotSetup.Entry 265 300 line point x.mem ∧ x.pc = pre.length ∧
    ∀ bit : Bool, ∃ z k, z ∈ (run P k x).support ∧
      Ready true x 265 300 (cvpBits line point).length line point (fun _ => bit) z ∧
      scale .left bit ≠ scale .right bit ∧
      ∀ (side : Side) (front back : Program),
        let Q := front ++ (code side.variant front.length ++ back)
        ∃ u y : State, u.pc = front.length ∧ Gap side z.mem u.mem ∧ CheckedSide side bit Q u y := by
  intro P
  obtain ⟨s, src, high, _, _⟩ := fixture line point old 300 (by decide)
  let x : State := ⟨pre.length,s,false,time,peak⟩
  have entry : HotSetup.Entry 265 300 line point x.mem :=
    ⟨src.toPorts, src.high, by decide, src.wire, fun i hi => (high i hi).trans (clean i hi)⟩
  obtain ⟨μ, exec, stage⟩ := HotSetup.cached_stage (x := x) (P := P) entry line_rank rfl
    (located pre _ rest)
  refine ⟨x, entry, rfl, fun bit => ?_⟩
  obtain ⟨z, k, mem, reach, _⟩ := exec.reaches (fun _ => bit)
  have r := (stage.post _ mem).1
  refine ⟨z, k, reach, r, unequal bit, fun side front back => ?_⟩
  obtain ⟨v, gap⟩ := allocate side z.mem r.kept.clean
  let u : State := ⟨front.length,v,false,z.time,z.peak⟩
  obtain ⟨y, check⟩ := checked_side (u := u) (P := front ++ (code side.variant front.length ++ back))
    r gap rfl (located front _ back)
  exact ⟨u, y, rfl, gap, check⟩

#print axioms allocate
#print axioms scale_value
#print axioms unequal
#print axioms checked_side
#print axioms both
end CVPRelease.ListHeaders.Boundary
