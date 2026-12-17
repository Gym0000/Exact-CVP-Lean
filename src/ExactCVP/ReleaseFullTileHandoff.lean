import ExactCVP.ReleaseFullTilePlaced

/-! # The live boundary with the signed minimum program -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
variable {H : Program} {s t : State} {a b c d T w : ℕ} {l : Locations}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}


variable {Z : Program}

/-- The input, liveness, space invariant and placement needed by
SignedRAM.physical, all at the very same returned state. -/
theorem Return.handoff (r : Return H s t l w J g)
    (next : Guest.Placed H (s.pc+232) (SignedRAM.code (s.pc+232) Z)) :
    Dock.Resident (src l.pad T d) (base l.pad T d) (Edge.accWidth w d)
      (J.weights g).ab (J.weights g).bc (J.weights g).ca t.mem ∧
    t.halted = false ∧ WellFormed t ∧ Guest.Placed H t.pc (SignedRAM.code t.pc Z) :=
  ⟨r.result.resident,r.live,r.well_peak.1,by rw [r.next]; exact next⟩

/-- Stop immediately before the first instruction of the signed solver.
The following code can have any length and does not affect this bill. -/
theorem at_signed (a0 : Input l w J g s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc ++ SignedRAM.code (s.pc+232) Z)) :
    ∃ t, Return H s t l w J g ∧ Guest.Placed H t.pc (SignedRAM.code t.pc Z) ∧
      H[t.pc]? = some (.const 35 0) ∧ t.mem 35 = s.mem 35 := by
  obtain ⟨t,r⟩ := placed a0 live (Compile.placed_left here)
  have right := Compile.placed_right here
  rw [code_length] at right
  have pl := (r.handoff right).2.2.2
  have dock : Guest.Placed H t.pc (Dock.code t.pc) := Compile.placed_left pl
  refine ⟨t,r,pl,Dock.first dock,r.frame _ ?_⟩
  have := a0.layout.high
  rw [mem_writes]
  omega

theorem embedded (before after : Program) (pc : s.pc = before.length)
    (a0 : Input l w J g s.mem) (live : s.halted = false) :
    let H := before ++ code before.length ++ after
    ∃ t, Return H s t l w J g ∧ H[t.pc]? = after[0]? := by
  intro H
  have pl : Guest.Placed H s.pc (code s.pc) := by
    rw [pc]
    exact Dock.placed_between before (code before.length) after
  obtain ⟨t,r⟩ := placed a0 live pl
  refine ⟨t,r,?_⟩
  have pos : t.pc = (before ++ code before.length).length := by
    rw [List.length_append,code_length,r.next,pc]
  rw [pos,List.getElem?_append_right le_rfl,Nat.sub_self]

/-- The descriptor bank remains usable by index lifting even after the
solver's allowed footprint. This uses only the solver's frame. -/
theorem signed_safe {i base N h : ℕ} (hi : 258 ≤ base) (lo : 100 ≤ i) (up : i ≤ 124) :
    i ∉ SignedRAM.writes base N h := by
  have := Dock.base_le_dst base N
  have := Dock.dst_lt_p base N h
  simp only [SignedRAM.writes,Dock.mem_writes,Cycle.writes,Cycle.allowance,Finset.mem_union,
    VoteEnter.mem_allowance,WalkAdvance.mem_writes,WalkFinish.mem_writes,WalkInit.mem_writes,
    Repeat.mem_scratch]
  omega

theorem Return.after_signed (r : Return H s t l w J g) {h : ℕ} {u : Memory}
    (fr : SameOutside (SignedRAM.writes (base l.pad T d) T h) t.mem u) :
    Original l J g u ∧ Padded l.pad J g u ∧
      BlockABI.SignedAt u (src l.pad T d) (J.weights g).ab (J.weights g).bc (J.weights g).ca ∧
      (∀ i, 100 ≤ i → i ≤ 124 → u i = t.mem i) := by
  have out := r.result
  have lay := out.input.layout
  have high := lay.high
  have low := out.resident.low
  have safe (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 124) :=
    fr i (signed_safe low lo hi)
  have same (i : ℕ) (lo : 257 ≤ i) (hi : i < base l.pad T d) :=
    fr i (SignedRAM.keep_low i lo hi)
  have hs : l.pad ≤ src l.pad T d := Nat.le_add_right ..
  have hb := out.resident.ordered
  have keep {p : ℕ} {X : IntTable T d} (hp : 256 < p) (e : p+T*d ≤ src l.pad T d)
      (tab : TableAt t.mem p X) : TableAt u p X := by
    intro i j
    have := Edge.flat_bound i j
    exact (same _ (by omega) (by omega)).trans (tab i j)
  refine ⟨out.input.original.keep lay (fun i lo hi => safe i lo (by omega))
    (fun i lo hi => same i lo (by omega)),?_,ShiftBlock.signed_frame out.resident.signed ?_,safe⟩
  · refine ⟨keep (by omega) ?_ out.padded.xs,keep (by omega) ?_ out.padded.ys,
      keep (by omega) ?_ out.padded.zs⟩ <;> unfold src triple <;> omega
  · intro i hi
    rw [mem_rg] at hi
    exact same i (by omega) (by omega)

#print axioms Return.handoff
#print axioms at_signed
#print axioms embedded
#print axioms Return.after_signed

end CVPRelease.FullTile
