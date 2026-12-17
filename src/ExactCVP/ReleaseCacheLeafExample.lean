import ExactCVP.ReleaseCacheLeafBoundary
import ExactCVP.ReleaseCacheLeafPacked

/-! # Dirty-memory physical tests with arbitrary relocation and continuation -/

namespace CVPRelease.CacheLeaf.Boundary

open LinftySVP.Algorithm (Memory Program State run init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf.Boundary (three host host_at)
open LeafBatch.Boundary (timeout later timeout_value later_value rankZero)
open LeafPorts.Boundary (three_full three_stride)

/-- The actual two-record execution starts with arbitrary old output cells.
The first draw exhausts its tickets. The second one chooses a different
signed suffix, with the same reduced width and reuse of the same workspace. -/
theorem signed_pair (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let b := packed 258 3 1 3
    let P := host pc text tail
    ∃ m, Input C three b.a 2 b.s b.v m ∧ m 254 = old 254 ∧ m 255 = old 255 ∧
      (∀ l, b.a.rows ≤ l → m l = old l) ∧
      let z := {init m with pc := pc, time := clock, peak := peak}
      ∃ w j u τ, Execution C three b.a 2 b.s b.v P z w j ∧
        WordsAt w.mem b.a.rows [0,1,0,1,1,1,0,1] ∧ WordsAt w.mem b.a.qs [1,1] ∧
        w.mem 254 = 582680415456 ∧
        Tapes three b.a 2 P z w u j (ticks C three) (fee C three b.s b.v pc)
          (writes three b.a b.s) τ ∧
        ∃ x ∈ τ.support, x.value = [timeout, later] ∧ failures three x.value = [true,false] ∧
          x.state ∈ (run P x.ticks z).support ∧ x.state.pc = pc+843 ∧
          WordsAt x.state.mem (LeafPorts.dest three b.a) [3,-3,1] ∧
          x.state.mem (LeafPorts.dest three b.a+4) = 3 ∧
          x.state.mem (LeafPorts.dest three b.a+5) = -1 := by
  intro b P
  obtain ⟨m, layout, input, _, old₁, old₂, dirty⟩ :=
    packed_input C three (p := 258) (by decide) 2 old
  refine ⟨m, input, old₁, old₂, dirty, ?_⟩
  intro z
  have valid := LeafBatch.Boundary.three_valid 2 pc
  obtain ⟨w,j,u,τ,e,all⟩ := tape_producer (z := z) represents three_full valid.positive
    valid.original layout input rfl (host_at pc text tail)
  have rows := e.ready.ports.arrays.rows
  have widths := e.ready.ports.arrays.pairs
  have stride : w.mem 254 = (LeafPorts.stride three : ℤ) := e.ready.scan.stride
  rw [empty_shear.1] at rows
  rw [empty_shear.2.1] at widths
  rw [three_stride] at stride
  obtain ⟨x,hx,val,hit,_⟩ := all.realize [timeout,later] rfl
  have out := all.outcome hx
  have loc : w.pc = pc+243 := e.paid.pc
  refine ⟨w,j,u,τ,e,rows,widths,stride,all,x,hx,val,by rw [val, exhausted],hit,
    out.pc.trans (by rw [loc]),?_⟩
  have data : WordsAt x.state.mem (LeafPorts.dest three b.a)
      ((x.value.map (three.reader.read three.M)).flatMap vw) := out.data
  rw [val, List.map_cons, List.map_cons, List.map_nil, List.flatMap_cons, timeout_value,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at data
  generalize LeafPorts.dest three b.a = base at data ⊢
  obtain ⟨left,right⟩ := ReverseRAM.array_append.mp data
  have cells := CenterRAM.coord_fields.mp right
  exact ⟨left, (cells 1).trans later_value.1, (cells 2).trans later_value.2⟩

/-- No columns at all, with one empty child. No materialized entry,
target or diagonal word is necessary. The denominator is still positive. -/
theorem empty (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let X₀ : GramCore.Data 0 (15*0+0) := fun _ _ => 0
    let y₀ : GramCore.Column 0 := fun _ => 0
    let b := packed 258 0 0 1
    let P := host pc prelude tail
    ∃ m, Input (GramRebase.cache 7 X₀ y₀) rankZero b.a 0 b.s b.v m ∧
      m 254 = old 254 ∧ m 255 = old 255 ∧
      let z := {init m with pc := pc, time := clock, peak := peak}
      ∃ w j, j ≤ 27 ∧ run P j z = PMF.pure w ∧ w.pc = pc+243 ∧
        w.mem 212 = 0 ∧ w.mem 213 = 0 ∧ w.mem 254 = (LeafPorts.stride rankZero : ℤ) ∧
        ∀ i ≤ j, ∀ u ∈ (run P i z).support, ∀ l, 259 ≤ l → u.mem l = old l := by
  intro X₀ y₀ b P
  have rep : GramRebase.Represents X₀ y₀ 7 rankZero.A rankZero.t :=
    ⟨by decide, fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
  have full : LinearIndependent ℚ rankZero.A.col :=
    Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 i
  obtain ⟨m, layout, input, _, old₁, old₂, dirty⟩ :=
    packed_input (GramRebase.cache 7 X₀ y₀) rankZero (p := 258) (by decide) 0 old
  refine ⟨m, input, old₁, old₂, ?_⟩
  intro z
  obtain ⟨_, w,j,e,bound,ret,width,total,stride,keep⟩ :=
    zero_cut (z := z) rep full layout input rfl (host_at pc prelude tail)
  exact ⟨w,j,bound,ret,e.paid.pc,width,total,stride,fun i hi u hu l hl =>
    (keep i hi u hu l (by omega)).trans (dirty l hl)⟩

#print axioms signed_pair
#print axioms empty

end CVPRelease.CacheLeaf.Boundary
