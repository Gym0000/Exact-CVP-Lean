import ExactCVP.ReleaseIssuedClipFrame

/-! # Physical exit, correlation with the guest and failed parser paths -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Program State run WellFormed execute)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Call Plan)
open Issued (dst frontier read)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {m n b q r p z o u T : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Coeff n))}
  {y : Exit Mark} {v : Exit (Coeff n)} {c : Call m n}

theorem clip_zero (A : Basis m n) (u : ℕ) : Moves.clip A u 0 = 0 := by
  unfold Moves.clip
  split <;> rfl

theorem absent (A : Basis m n) (u : ℕ) (c : Call m n) : value A u c none = 0 :=
  clip_zero A u

namespace Run
variable (h : Run H S s b q r p z o u e X A c T μ ν)
include h

theorem exit (hv : v ∈ ν.support) :
    let B := cost p s.pc S.length u T e X c
    v.ticks ≤ B ∧ v.state ∈ (run H v.ticks s).support ∧
    v.state.pc = s.pc + (program s.pc S).length ∧ v.state.halted = false ∧
    WellFormed v.state ∧ v.state.time ≤ s.time + B ∧ v.state.peak ≤ s.peak + 2*B ∧
    Result b q p z o u e X A c s.mem v.state.mem ∧
    SameOutside (changes r p z o m n (length c) (v.state.mem 11).toNat) s.mem v.state.mem := by
  intro B
  obtain ⟨y,hy,visit⟩ := h.visit hv
  obtain ⟨_,_,path⟩ := visit.path
  obtain ⟨_,_,pc,_,_,time,_⟩ := h.issued.exit hy
  have next : v.state.pc = s.pc + (program s.pc S).length := by
    rw [path.next,pc,program,List.length_append,tail_length,Nat.add_assoc]
  have endEq : v.state.pc = endPC s.pc S.length := by rw [next,program_length]; rfl
  have elapsed : v.state.time ≤ s.time + B := by
    have feeBound := path.time
    rw [endEq] at feeBound
    unfold B cost price
    rw [← Nat.add_assoc]
    exact feeBound.trans (Nat.add_le_add_right time _)
  have reach := h.physical.physical v hv
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H _ s _ h.issued.well reach
  exact ⟨h.priced.bounded v hv,reach,next,path.paid.live,
    Verdict.run_wellFormed H _ h.issued.well reach,elapsed,by omega,(h.result hv).1,h.frame hv⟩

/-- All other high caller cells are unchanged. The upper interval is
unbounded, so this also covers addresses beyond all guest storage. -/
theorem high (hv : v ∈ ν.support) (i : ℕ) (hi : 256 < i)
    (field : i ∉ rg r (QueryRAM.count m n)) (zero : i ∉ rg z m) (out : i ∉ rg o n)
    (away : i < p ∨ frontier p (length c) ≤ i) : v.state.mem i = s.mem i := by
  rcases away with low | top
  · apply h.frame hv
    rw [changes,Finset.mem_union,Issued.mem_writes,QueryRAM.wire_mem,Issued.mem_changes,
      mem_writes,dst,Issued.out]
    rw [mem_rg] at field zero out
    omega
  · exact ((h.result hv).1.clean i top).trans (h.issued.entry.clean i
      ((before_table p _).trans ((Nat.le_add_right ..).trans top))).symm

/-- Pair the very same guest sample with the final memory observation.
In particular the laws are not obtained by independently drawing a reply. -/
theorem guestLaw :
    ∃ g : Exit Mark → Exit (Coeff n), ν = μ.map g ∧
      (∀ y ∈ μ.support, Visit H b q p z o u e X A c y (g y)) ∧
      μ.map (fun y => (Simulation.result y,output n (g y).state.mem)) =
      (execute S (svpBits c.query) (T+1)).map (fun t =>
        (t,value A u c (Decode.reply n (ShortBits.cap (length c)) t.mem))) := by
  obtain ⟨g,eq,valid⟩ := h.coupled
  refine ⟨g,eq,valid,?_⟩
  rw [← h.issued.exactLaw,PMF.map_comp]
  apply Flow.map_on
  intro y hy
  have visit := valid y hy
  have readEq := (h.issued.read_eq hy).trans (h.issued.observed hy).1
  exact Prod.ext rfl (visit.resident.symm.trans (visit.answer.trans
    (congrArg (value A u c) readEq)))

/-- Even a rejection after n committed fields is governed by the parser
flag. The actual MatVec rejection code avoids both payload ranges. -/
theorem malformed (hy : y ∈ μ.support) (visit : Visit H b q p z o u e X A c y v)
    (bad : Decode.reply n (ShortBits.cap (length c)) y.value.guest.mem = none) :
    v.state.mem 2 = 0 ∧ v.state.mem 216 = 0 ∧ v.value = 0 ∧ Edge.RowAt v.state.mem o (0 : Coeff n) ∧
    ∃ t, run H 13 y.state = PMF.pure t ∧ t.mem 216 = 0 ∧
      MatVec.AvoidsInputs H t (MatVec.ticks n 0+4) q (dst p (length c)) n n := by
  have no : read n y.state.mem = none :=
    (h.issued.read_eq hy).trans ((h.issued.observed hy).1.trans bad)
  have off := (h.issued.observed hy).2.1.mpr bad
  obtain ⟨_,_,path⟩ := visit.path
  obtain ⟨t,_,_,_,copy,ready,site,_,_,_,_,_,finish⟩ := path.split
  rw [no] at ready
  have flag : t.mem 216 = 0 := ready.args.flag
  have last : v.state.mem 216 = 0 := by
    have := h.layout.zeroHigh
    have := h.layout.outputHigh
    refine (finish.frame 216 ?_).trans flag
    simp only [ClipRAM.finishWrites,ClipRAM.afterWrites,ClipRAM.switchWrites,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,MatVec.mem_writes,ClipRAM.mem_writes]
    omega
  refine ⟨(h.layout.registers path.paid.frame _ (by decide)).trans off,last,
    by rw [visit.answer,no,absent],?_,t,copy.law,flag,?_⟩
  · have out := path.result.output
    rw [no] at out
    exact (show value A u c none = 0 from absent ..) ▸
      (show Edge.RowAt v.state.mem o (value A u c none) from out)
  · have dec := (h.layout.finish (u := u) (w := payloadWidth e X c) (run_cap h.issued)).decoder
    exact MatVec.decode_reject_avoids dec ready.args rfl copy.live site.first

end Run
end CVPRelease.IssuedClip
