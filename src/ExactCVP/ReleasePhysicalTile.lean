import ExactCVP.ReleaseFullTile

/-! # One complete placed signed experiment on three rectangular tables -/
namespace CVPRelease.PhysicalTile
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open FullTile (Locations)
open CVPRelease.Flow

variable {a b c d N w : ℕ} {l : Locations} {H Z : Program} {s t : State}
    {J : Split.IntInput a b c d} {g : Split.BlockId a b c N} {T : ℕ → ℕ}

def code (pc : ℕ) (Z : Program) :=
  FullTile.code pc ++ SignedRAM.code (pc+232) Z

theorem size (pc : ℕ) (Z : Program) : (code pc Z).length = 851 + 16*Z.length := by
  rw [code,List.length_append,FullTile.code_length,SignedRAM.length]
  omega

def ht (J : Split.IntInput a b c d) (g : Split.BlockId a b c N) :=
  let x := J.weights g
  height (encode x.ab x.bc x.ca)

def next (pad N d h : ℕ) := Dock.bank (FullTile.base pad N d) N h

def cap (Z : Program) (T : ℕ → ℕ) (pc a b c pad N d w h : ℕ) :=
  Cycle.add (FullTile.charge a b c pad N d w pc)
    (SignedRAM.price Z T (pc+232) (FullTile.base pad N d) N (Edge.accWidth w d) h)

def writes (pad N d h : ℕ) :=
  FullTile.writes pad N d ∪ SignedRAM.writes (FullTile.base pad N d) N h

theorem kept {i pad h : ℕ} (base : 258 ≤ pad)
    (outside : (100 ≤ i ∧ i < 120) ∨ (125 ≤ i ∧ i < 200) ∨ (257 ≤ i ∧ i < pad)) :
    i ∉ writes pad N d h := by
  have hp : pad ≤ FullTile.base pad N d :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have := Dock.base_le_dst (FullTile.base pad N d) N
  have := Dock.dst_lt_p (FullTile.base pad N d) N h
  simp only [writes,Finset.mem_union,FullTile.mem_writes,SignedRAM.writes,Dock.mem_writes,
    Cycle.writes,Cycle.allowance,VoteEnter.mem_allowance,WalkAdvance.mem_writes,
    WalkFinish.mem_writes,WalkInit.mem_writes,Repeat.mem_scratch]
  omega

structure End (Z : Program) (s : State) (l : Locations) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c N) (bound : Adaptive.Charge) (y : Exit (Option (Coord N))) : Prop where
  pc : y.state.pc = s.pc + (code s.pc Z).length
  live : y.state.halted = false
  well : WellFormed y.state
  original : FullTile.Original l J g y.state.mem
  result : BlockABI.Result y.state.mem y.value
  observe : BlockABI.observe N y.state.mem = y.value
  zero : y.value = none → ∀ i, 250 ≤ i → i ≤ 253 → y.state.mem i = 0
  ptr : y.state.mem 220 = (next l.pad N d (ht J g) : ℤ)
  clean : Guest.Clean (next l.pad N d (ht J g)) y.state.mem
  same : SameOutside (writes l.pad N d (ht J g)) s.mem y.state.mem
  duration : y.ticks ≤ bound.ticks
  cost : y.state.time ≤ s.time+bound.time
  peak : y.state.peak ≤ s.peak+2*(y.state.time-s.time)

theorem End.enlarge {y} {e f : Adaptive.Charge} (r : End Z s l J g e y) (le : e.fits f) :
    End Z s l J g f y :=
  ⟨r.pc,r.live,r.well,r.original,r.result,r.observe,r.zero,r.ptr,r.clean,r.same,
    r.duration.trans le.1,r.cost.trans (Nat.add_le_add_left le.2 _),r.peak⟩

theorem physical (calls : Signed.Calls Z T) (input : FullTile.Input l w J g s.mem)
    (live : s.halted = false) (wf : WellFormed s)
    (here : Guest.Placed H s.pc (code s.pc Z)) :
    let payment := cap Z T s.pc a b c l.pad N d w (ht J g)
    let x := J.weights g
    ∃ μ : PMF (Exit (Option (Coord N))), Segment H s payment.ticks μ ∧
      μ.map Exit.value = Signed.law Z T input.pos x.ab x.bc x.ca ∧
      μ.map (fun y => BlockABI.observe N y.state.mem) = Signed.law Z T input.pos x.ab x.bc x.ca ∧
      ∀ y ∈ μ.support, End Z s l J g payment y := by
  intro payment x
  obtain ⟨t,f,pl,_⟩ := FullTile.at_signed input live here
  have resident := f.result.resident
  obtain ⟨μ,seg,law,read,all,_⟩ := SignedRAM.physical calls resident f.live f.well_peak.1 pl
  have joint : Segment H s payment.ticks (μ.map (Exit.after (FullTile.ticks N d))) := by
    have h := seg.prepend f.run_eq
    rw [f.next] at h
    exact h
  refine ⟨_,joint,?_,?_,?_⟩
  · rw [PMF.map_comp]; exact law
  · rw [PMF.map_comp]; exact read
  · intro y hy
    have peak := peak_le_initial_plus_twice_elapsed H _ s y.state wf (joint.physical y hy)
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have a := all z hz
    have old := (f.after_signed a.frame).1
    refine ⟨?_,a.live,a.well,old,a.result,a.read,a.zero,a.free,a.clean,?_,?_,?_,peak⟩
    · simp only [Exit.after,a.pc,f.next,SignedRAM.length,size]; omega
    · intro i hi
      rw [writes,Finset.mem_union] at hi
      exact (a.frame i (fun h => hi (.inr h))).trans (f.frame i (fun h => hi (.inl h)))
    · have zt := a.ticks
      rw [f.next] at zt
      exact Nat.add_le_add le_rfl zt
    · have zt := a.time
      rw [f.next] at zt
      exact (zt.trans (Nat.add_le_add_right f.time_le _)).trans_eq (Nat.add_assoc ..)

#print axioms code
#print axioms physical
end CVPRelease.PhysicalTile
