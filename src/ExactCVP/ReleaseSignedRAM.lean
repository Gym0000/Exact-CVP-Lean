import ExactCVP.ReleaseDock
import ExactCVP.ReleaseCyclePrice
import ExactCVP.ReleasePrefixFlow

/-!
# Signed minimum directly from the three signed edge arrays

The only setup words are the dimension and two pointers. The program
computes the precision, the padded side, the multiplier and the workspace
itself. Register 220 returns the beginning of a restored clean tail.
-/
namespace CVPRelease.SignedRAM
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open CVPRelease.Flow
open scoped ENNReal

variable {H Z : Program} {N w src base h k : ℕ} {T : ℕ → ℕ} {s t : State}
    {A B C : Edge N}

def code (pc : ℕ) (Z : Program) := Dock.code pc ++ Cycle.code (pc+262) Z

theorem length (pc : ℕ) (Z : Program) : (code pc Z).length = 619+16*Z.length := by
  rw [code,List.length_append,Dock.code_length,Cycle.code_length]
  omega

def visit (Z : Program) (T : ℕ → ℕ) (pc base N h : ℕ) :=
  Cycle.cap Z (pc+262) N h base (Dock.p base N h) (Dock.bank base N h) T

def price (Z : Program) (T : ℕ → ℕ) (pc base N w h : ℕ) :=
  Cycle.add (Dock.charge base N w pc) (visit Z T pc base N h)

def writes (base N h : ℕ) :=
  Dock.writes base N ∪ Cycle.writes (Dock.dst base N) (Dock.p base N h) (Dock.p base N h) N h

theorem keep (i : ℕ) (lo : i = 220 ∨ 257 ≤ i) (hi : i < base) :
    i ∉ Cycle.writes (Dock.dst base N) (Dock.p base N h) (Dock.p base N h) N h := by
  have := Dock.base_le_dst base N
  have := Dock.dst_lt_p base N h
  simp only [Cycle.writes,Cycle.allowance,Finset.mem_union,VoteEnter.mem_allowance,
    WalkAdvance.mem_writes,WalkFinish.mem_writes,WalkInit.mem_writes,Repeat.mem_scratch]
  omega

theorem keep_low (i : ℕ) (lo : 257 ≤ i) (hi : i < base) : i ∉ writes base N h := by
  rw [writes, Finset.mem_union]
  exact not_or.mpr ⟨by rw [Dock.mem_writes]; omega,keep i (.inr lo) hi⟩

structure End (Z : Program) (T : ℕ → ℕ) (s : State) (base w h : ℕ)
    (y : Exit (Option (Coord N))) : Prop where
  pc : y.state.pc = s.pc + (code s.pc Z).length
  live : y.state.halted = false
  well : WellFormed y.state
  free : y.state.mem 220 = (Dock.bank base N h : ℤ)
  clean : Guest.Clean (Dock.bank base N h) y.state.mem
  result : BlockABI.Result y.state.mem y.value
  read : BlockABI.observe N y.state.mem = y.value
  zero : y.value = none → ∀ i, 250 ≤ i → i ≤ 253 → y.state.mem i = 0
  frame : SameOutside (writes base N h) s.mem y.state.mem
  ticks : y.ticks ≤ (price Z T s.pc base N w h).ticks
  time : y.state.time ≤ s.time + (price Z T s.pc base N w h).time
  peak : y.state.peak ≤ s.peak + 2*(y.state.time-s.time)

theorem close (wf : WellFormed s) (setup : Dock.Return H s t k src base w A B C)
    {y : Exit (Option (Coord N))}
    (realized : y.state ∈ (run H y.ticks t).support)
    (next : let h := height (encode A B C)
            let q := Dock.p base N h
            Cycle.End Z T t h base (Dock.dst base N) q q (Dock.bank base N h) y) :
    End Z T s base w (height (encode A B C)) (Exit.after k y) := by
  let h := height (encode A B C)
  have reach : t ∈ (run H k s).support := by rw [setup.run_eq,PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H _ s t reach
  have bound := peak_le_initial_plus_twice_elapsed H _ s t wf reach
  have ht := setup.time_le
  have low : 220 < base := by have := setup.entry.ordered; have := setup.entry.high; omega
  refine ⟨?_,next.live,next.well,?_,next.clean,next.result,next.observe,next.abort,
    ?_,?_,?_,?_⟩
  · simp only [Exit.after,next.next,setup.next,Cycle.code_length,length]; omega
  · exact (next.frame 220 (keep 220 (.inl rfl) low)).trans setup.result.input.bank
  · intro i hi
    rw [writes,Finset.mem_union] at hi
    exact (next.frame i (fun h => hi (.inr h))).trans (setup.frame i (fun h => hi (.inl h)))
  · apply Nat.add_le_add setup.move.bound.1
    unfold visit
    rw [← setup.next]
    exact next.ticks
  · have a := next.time
    rw [setup.next] at a
    exact (a.trans (Nat.add_le_add_right ht _)).trans_eq (Nat.add_assoc ..)
  · have late := next.peak
    have tailTime := FasterSVP.RAM.run_time_mono H _ _ _ realized
    change y.state.peak ≤ _
    simp only [Exit.after]
    omega

theorem physical (calls : Signed.Calls Z T) (input : Dock.Resident src base w A B C s.mem)
    (live : s.halted = false) (wf : WellFormed s) (here : Guest.Placed H s.pc (code s.pc Z)) :
    let h := height (encode A B C)
    let b := price Z T s.pc base N w h
    let best := decode input.pos (minimum (encode A B C) 0)
    ∃ μ : PMF (Exit (Option (Coord N))),
      Segment H s b.ticks μ ∧ μ.map Exit.value = Signed.law Z T input.pos A B C ∧
      μ.map (fun y => BlockABI.observe N y.state.mem) = Signed.law Z T input.pos A B C ∧
      (∀ y ∈ μ.support, End Z T s base w h y) ∧ Walk.First A B C best ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure
        {y | End Z T s base w h y ∧ BlockABI.observe N y.state.mem = some best} ∧
      ∀ a ≥ b.ticks, run H a s = μ.bind (fun y => run H (a-y.ticks) y.state) := by
  intro h b best
  obtain ⟨t,k,setup,pl⟩ := Dock.at_cycle input live here
  obtain ⟨μ,seg,law,read,all,first,hit,_⟩ :=
    Cycle.physical input.pos A B C calls pl setup.live setup.well
      setup.result.input setup.result.layout
  have paid : Segment H s b.ticks (μ.map (Exit.after k)) := by
    apply (seg.prepend setup.run_eq).weaken
    rw [setup.next]
    exact Nat.add_le_add setup.move.bound.1 le_rfl
  refine ⟨_,paid,?_,?_,?_,first,?_,paid.resume⟩
  · rw [PMF.map_comp]; exact law
  · rw [PMF.map_comp]; exact read
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact close wf setup (seg.physical z hz) (all z hz)
  · rw [PMF.toOuterMeasure_map_apply]
    exact hit.trans (μ.toOuterMeasure_mono fun y hy => ⟨close wf setup (seg.physical y hy.2) hy.1.1,hy.1.2⟩)

#print axioms code
#print axioms physical
end CVPRelease.SignedRAM
