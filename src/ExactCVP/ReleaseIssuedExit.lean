import ExactCVP.ReleaseIssuedFrame

/-! # Physical time, resumption and the decoder suffix of the same run -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program State bits WellFormed run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open ShortBits (cap)
open Spec (Basis svpBits)
open MatVec (Mat)
open Simulation (Mark)
open CVPRelease.Flow (Exit)
open QueryRAM (inputBits)

open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {m n b q r p T : ℕ} {a e : ℤ} {X : Mat m n} {D : Mat n n}
  {Q : Basis m n} {H S : Program} {s : State}
variable {μ : PMF (Exit Mark)} {y : Exit Mark}

namespace Run
variable (h : Run H S s b q r p e a X D Q T μ)
include h

/-- The charged state is the live state at the first instruction after
the installed text, on the same path that carries the observed mark. -/
theorem exit (hy : y ∈ μ.support) :
    let l := (svpBits Q).length
    let budget := price p s.pc S.length m n (inputBits e X D) (bits a) l T
    y.ticks ≤ budget ∧ y.state ∈ (run H y.ticks s).support ∧
    y.state.pc = s.pc + (program s.pc S).length ∧ y.state.halted = false ∧
    WellFormed y.state ∧ y.state.time ≤ s.time + budget ∧
    y.state.peak ≤ s.peak + 2*budget ∧
    Retained b q r p (inputBits e X D) a X D Q y.state.mem ∧
    SameOutside (writes r p m n l (y.state.mem 11).toNat) s.mem y.state.mem := by
  intro l budget
  have path := h.priced.physical _ hy
  have peak := peak_le_initial_plus_twice_elapsed H _ s _ h.well path
  refine ⟨h.priced.bounded _ hy, path, ?_, ?_, ?_, ?_, ?_, h.retained hy, h.frame hy⟩
  all_goals
    obtain ⟨_,_,_,_,built,call,rfl⟩ := h.linked
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have ret := call.valid z hz
  · rw [program_length]
    simp only [Exit.after, ret.next, built.pc]
    omega
  · exact ret.live
  · exact ret.well
  all_goals
    have t := ret.elapsed
    rw [built.pc] at t
    have le : z.state.time ≤ s.time + budget := by
      unfold budget price l
      rw [← Nat.add_assoc]
      exact t.trans (Nat.add_le_add_right built.time _)
  · exact le
  · simp only [Exit.after] at peak ⊢
    omega

theorem resume {N : ℕ} (enough : ticks m n (inputBits e X D) (svpBits Q).length T ≤ N) :
    run H N s = μ.bind (fun z => run H (N-z.ticks) z.state) :=
  h.segment.resume N enough

theorem polynomial :
    let l := (svpBits Q).length
    let w := inputBits e X D
    price p s.pc S.length m n w (bits a) l T ≤
      hostPoly p.size s.pc.size m n w (bits a) +
      Decode.price (frontier p l) p (s.pc+137) S.length l T := by
  obtain ⟨_,_,_,_,built,_⟩ := h.linked
  exact price_le built.encoded.fits _

/-- Recover a placed parser execution from the original entry. In particular,
its physical start state is reachable after the wire, prologue and tag call. -/
theorem suffix (hy : y ∈ μ.support) :
    let l := (svpBits Q).length
    let C := cap l
    let F := frontier p l
    let d := dst p l
    ∃ t : State, ∃ j fs tail k, y.ticks = j+k ∧ t ∈ (run H j s).support ∧
      t.pc = Decode.entry (s.pc+137) S.length ∧
      At H t.pc (Decode.image t.pc) ∧ run H k t = PMF.pure y.state ∧
      PrefixIn Decode.text t.mem k (Parse.Dynamic.domain d fs.length) ∧
      SameOutside (Parse.Dynamic.domain d fs.length) t.mem y.state.mem ∧
      Runs (Decode.window F C) Decode.text t.mem (Decode.fuel C) (Parse.Dynamic.domain d fs.length)
        (Decode.Result n C (out p l) d y.value.guest.mem fs tail) ∧
      Decode.Result n C (out p l) d y.value.guest.mem fs tail y.state.mem := by
  obtain ⟨_,_,i,_,built,call,rfl⟩ := h.linked
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨_,tag,link⟩ := call.linked
  obtain ⟨t,ht,_,fs,tail,k,ret,eq⟩ := link z hz
  refine ⟨t.state,i+12+t.ticks,fs,tail,k,?_,?_,?_,ret.placed,ret.law,
    ret.pre,ret.frame,ret.runs,ret.result⟩
  · simp only [Exit.after, eq, Nat.add_assoc]
  · rw [LinftySVP.Algorithm.run_add, built.law, PMF.pure_bind]
    exact tag.physical.physical _ ht
  · rw [← built.pc]
    exact (tag.valid t ht).next

end Run

#print axioms Run.exit
#print axioms Run.polynomial
#print axioms Run.resume
#print axioms Run.suffix

end CVPRelease.Issued
