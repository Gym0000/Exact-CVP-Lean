import ExactCVP.ReleaseBatchSetupWire

/-! From a memory postcondition to a live, charged handoff in the original host. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory State Program WellFormed run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l b j t : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : State} {H S : Program}

/-- Build the decoder call from the actual length header, tags and prologue results. -/
theorem decode_start (h : Entry x free n e X Q s.mem) (ready : Ready x free n e X Q u.mem)
    (live : u.halted = false) (well : WellFormed u) :
    let l := (svpBits Q).length
    let pp := p free m r n
    Decode.Start (Issued.frontier pp l) pp (Issued.out pp l) (Issued.dst pp l) r u (svpBits Q) := by
  intro l pp
  have hi : 258 ≤ pp := h.layout.high
  have fit : pp + 1 + l ≤ Issued.frontier pp l := by
    unfold Issued.frontier Issued.dst Issued.out
    omega
  have bank : Guest.Clean (Issued.frontier pp l) u.mem := by
    intro i above
    apply ready.clean
    change Issued.out pp l ≤ i
    unfold Issued.frontier Issued.dst at above
    omega
  have base : BoolCall.Start (Issued.frontier pp l) pp u (svpBits Q) :=
    ⟨live, well, ready.desc.bank, ready.desc.wire, by omega, by omega, fit,
      ready.encoded.source.header, ready.encoded.source.tags, bank⟩
  exact ⟨⟨base, ready.desc.copy, le_rfl, Nat.le_add_right (Issued.dst pp l) _⟩, hi, h.rankPos,
    h.rank_length, ready.desc.rank, ready.desc.table, le_rfl, le_rfl⟩

theorem start (h : Entry x free n e X Q s.mem) (ready : Ready x free n e X Q u.mem)
    (small : Edge.FitsTable w X) (live : u.halted = false) (well : WellFormed u) :
    let l := (svpBits Q).length
    let pp := p free m r n
    BatchPick.Start (F free m r n l) pp (Issued.out pp l) (Issued.dst pp l)
      x free (a free m r n) (score free m) w (k n) X Q u := by
  intro l pp
  have lo : free + m ≤ a free m r n := by unfold a score; omega
  have below := h.below
  exact ⟨⟨ready.args, ready.scores, ready.rounds, ready.matrix,
    fun i => ready.zeros _ (by omega) (by omega), by omega, lo,
    Nat.le_add_right (fields free m r n) _, le_rfl, small, h.buffers w l⟩,
    decode_start h ready live well, ready.left, ready.ptr, by unfold k; omega⟩

/-- All components refer to the same physical return. The charged count is t. -/
structure Run (H : Program) (s u : State) (t x free n w : ℕ) (e : ℤ)
    (X : Mat m r) (Q : Basis m r) : Prop where
  entry : Entry x free n e X Q s.mem
  initial : WellFormed s
  site : At H s.pc (program s.pc)
  steps : LinftySVP.Layered.Main.Impl.Kit.Steps
    (window free m r n (inputWidth e X) (svpBits Q).length) text s.mem u.mem t
  physical : QueryRAM.Returned (window free m r n (inputWidth e X) (svpBits Q).length)
    H s u text t (ticks m r (inputWidth e X)) (writes free m r n (svpBits Q).length)
  ready : Ready x free n e X Q u.mem
  handoff : BatchPick.Start (F free m r n (svpBits Q).length) (p free m r n)
    (Issued.out (p free m r n) (svpBits Q).length) (Issued.dst (p free m r n) (svpBits Q).length)
    x free (a free m r n) (score free m) w (k n) X Q u

theorem placed (h : Entry x free n e X Q s.mem) (small : Edge.FitsTable w X)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (program s.pc)) :
    ∃ u t, Run H s u t x free n w e X Q := by
  obtain ⟨z,t,path,le,res,fr,pre⟩ := runs h
  obtain ⟨u,mem,pc,alive,span⟩ := path s rfl
  subst z
  have spans := span H live site
  have full := spans u.pc pc.ge
  have exactPath : Edge.ExactRun (window free m r n (inputWidth e X) (svpBits Q).length)
      text s.mem u.mem t (writes free m r n (svpBits Q).length) := ⟨path,fr,pre⟩
  have ret : QueryRAM.Returned (window free m r n (inputWidth e X) (svpBits Q).length)
      H s u text t (ticks m r (inputWidth e X)) (writes free m r n (svpBits Q).length) := by
    refine ⟨pc,alive live,le,full.run,
      QueryRAM.billed exactPath deterministic live site full.run (alive live),
      spans,pre,pre H s rfl live site,fr,?_⟩
    rw [QueryRAM.charge_eq]
    exact full.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
  exact ⟨u,t,h,well,site,path,ret,res,start h res small ret.live (ret.well well)⟩

namespace Run
variable (h : Run H s u t x free n w e X Q)
include h

theorem pc : u.pc = s.pc + 183 := h.physical.pc

theorem pre : PrefixIn text s.mem t (writes free m r n (svpBits Q).length) := h.physical.pre

theorem frame_at (hj : j ≤ t) (hv : v ∈ (run H j s).support) :
    SameOutside (writes free m r n (svpBits Q).length) s.mem v.mem :=
  h.physical.frame_at hj hv

theorem preserve (hj : j ≤ t) (hv : v ∈ (run H j s).support) (i : ℕ)
    (range : 240 ≤ i ∧ i < 256 ∨ 258 ≤ i ∧ i < free) : v.mem i = s.mem i := by
  have high : free ≤ a free m r n := by unfold a score; omega
  exact keeps h.entry.freeHigh (h.frame_at hj hv) i (by omega)

theorem billed : DenomRAM.Billed H s u t := h.physical.bill

theorem resume (fuel : ℕ) : run H (t + fuel) s = run H fuel u := h.physical.resume fuel

theorem next (site : At H s.pc (program s.pc ++ BatchPick.program (s.pc+183) S)) :
    Guest.Placed H u.pc (BatchPick.program u.pc S) := by
  have pick := site.right
  rw [length] at pick
  rw [h.pc]
  exact pick

end Run

/-- Placement with the real two-save batch prefix immediately following setup.
This theorem stops before the first save and needs no execution bound on S. -/
theorem before_batch (h : Entry x free n e X Q s.mem) (small : Edge.FitsTable w X)
    (live : s.halted = false) (well : WellFormed s)
    (site : At H s.pc (program s.pc ++ BatchPick.program (s.pc+183) S)) :
    ∃ u t, Run H s u t x free n w e X Q ∧ Guest.Placed H u.pc (BatchPick.program u.pc S) := by
  obtain ⟨u,t,ret⟩ := placed h small live well site.left
  exact ⟨u,t,ret,ret.next site⟩

#print axioms decode_start
#print axioms start
#print axioms placed
#print axioms Run.pre
#print axioms Run.preserve
#print axioms Run.billed
#print axioms before_batch

end CVPRelease.BatchSetup
