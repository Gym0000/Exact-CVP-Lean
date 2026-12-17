import ExactCVP.ReleaseIssued
import ExactCVP.ReleaseClipRAM
import ExactCVP.ReleaseIssuedClipAsk
import ExactCVP.ReleaseIssuedClipDispatch
import ExactCVP.ReleaseIssuedClipTests

/-!
# A physical issued call followed by normalized decoding and clipping

* `program pc S` is the issued image followed by thirteen direct instructions
  and the 179 instructions of `ClipRAM.finishProgram`. Its length is
  `444 + 16 * S.length`. All placement theorems allow arbitrary surrounding code.
* `Layout` and `Reserved` specify the additional entry data. Registers
  240–245 hold m, the original matrix base, the zero-target base, the
  positive scale, the cut exponent and the output base. Registers 246–255
  are arbitrary. Both work buffers can contain stale data.
* `handoff`, `runs` and `placed_exit` start at any supported issued return.
  `Tail.split` records both the installed descriptors and the raw vector visit.
  `Tail.paid` includes the exact instruction bill and write prefix.
* `join` postprocesses the register law. `total` accepts an execution-bounded
  guest with no success guarantee. `release` handles prepared legal requests.
  `Run.memoryLaw`, `Run.jointLaw` and `Run.guestLaw` keep the observations tied
  to the same physical path. `Run.malformed` covers partial commits.
* `dispatchProgram` is a separate enclosing branch for the planner's 227
  request bit. The two local paths use the 220 bin bit and bypass the service.
  `dispatch` proves the physical clipped answer law for every prepared tape.
* `Boundary.mixed` uses a fair guest with one malformed and one accepted
  reply. The other tests cover the exact threshold, both sides of the
  status distinction at zero, and both local arms with arbitrary dirty memory.
-/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (Program State WellFormed run execute)
open LinftySVP.Algorithm.Structured (At SameOutside)
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Call Plan)
open CVPRelease.Flow (Exit Segment)
open Simulation (Mark)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (mem_rg)
open scoped ENNReal

variable {m n p b q r z o height u T : ℕ} {A : Basis m n} {c : Call m n}
  {tape : NetTape.Tape n height} {e : ℤ} {X : Mat m n} {H S : Program}
  {s : State} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Coeff n))} {ρ : ℝ}

/-- The normalized rational fields and the original tagged source still
encode the issued query after the two lower work buffers have changed. -/
theorem Run.encoded (h : Run H S s b q r p z o u e X A c T μ ν)
    {v : Exit (Coeff n)} (hv : v ∈ ν.support) :
    QueryRAM.Encoded r p (QueryRAM.inputBits e X c.change) c.query v.state.mem := by
  obtain ⟨y,hy,visit⟩ := h.visit hv
  obtain ⟨_,_,path⟩ := visit.path
  have old := (h.issued.retained hy).encoded
  have fields : WordsAt v.state.mem r (Spec.basisFields c.query) := by
    intro i
    have hi : i.val < QueryRAM.count m n :=
      lt_of_lt_of_eq i.isLt (Wire.basisFields_length c.query)
    exact ((h.layout.tables path.paid.frame).2.2 _ (mem_rg.mpr
      ⟨Nat.le_add_right ..,Nat.add_lt_add_left hi _⟩)).trans (old.output.fields i)
  have same (i : ℕ) : v.state.mem (p+i) = y.state.mem (p+i) :=
    h.layout.above path.paid.frame _ (Nat.le_add_right ..)
  exact ⟨QueryRAM.Output.ofWords fields old.output.fits,
    Issued.source_of_same old.source (fun i _ => same i),
    (Tags.stores_congr (m := OutStream.bufferView p v.state.mem)
      (u := OutStream.bufferView p y.state.mem) (same 0) (fun i _ => same (1+i))).mpr old.stores,
    fun i hi => (same i).trans (old.loaded i hi),old.fits⟩

/-- Reading the fixed destination directly gives the same kernel as
following the returned pointer. -/
theorem Run.bufferLaw (h : Run H S s b q r p z o u e X A c T μ ν) :
    ν.map (fun v => Edge.rowView v.state.mem o n) =
      (Decode.kernel S (svpBits c.query) T n).map
        (fun reply => Moves.clip A u ((Plan.ask c).finish reply)) := by
  refine Eq.trans (Flow.map_on ?_) h.law
  intro v hv
  exact funext (h.result hv).2.2.2

/-- A live physical return, its memory law, the corresponding guest and
the bill on the same sample. The success event concerns the guest alone.
Clipping an oversized valid answer may still produce zero. -/
theorem release (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A height tape = .ask c)
    (plan : MovePlan.Output A q s.mem (NetTape.prepare A height tape))
    (lay : Layout b q r p z o m n) (reserve : Reserved m b z u o e s.mem)
    (args : QueryRAM.Args b q r m n e s.mem) (left : Edge.TableAt s.mem b X)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (base : s.mem 204 = (p : ℤ)) (matrix : s.mem 226 = (q : ℤ)) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (program s.pc S)) :
    let x := svpBits c.query
    let T := Rect.cost hs n x.length
    let B := cost p s.pc S.length u T e X c
    ∃ μ ν, Issued.Answered H S s b q r p e X A height c (Rect.cost hs) μ ∧
      Run H S s b q r p z o u e X A c T μ ν ∧ B ≤ allowance S (Rect.cost hs) A X e height p s.pc u ∧
      Segment H s B ν ∧ μ.map Simulation.result = execute S x (T+1) ∧
      (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Decode.Success c.query (Issued.dst p x.length) y} ∧
      ν.map (fun v => output n v.state.mem) = (Decode.kernel S x T n).map
        (fun reply => Moves.clip A u ((Plan.ask c).finish reply)) ∧
      ν.map (fun v => output n v.state.mem) =
        (NetTape.answer (NetCall.service S (Rect.cost hs)) (.ask c)).map (Moves.clip A u) ∧
      (∀ N ≥ B, run H N s = ν.bind (fun v => run H (N-v.ticks) v.state)) ∧
      ∀ v ∈ ν.support, v.ticks ≤ B ∧ v.state ∈ (run H v.ticks s).support ∧
        v.state.pc = s.pc + (program s.pc S).length ∧ v.state.halted = false ∧
        WellFormed v.state ∧ v.state.time ≤ s.time + B ∧ v.state.peak ≤ s.peak + 2*B ∧
        Result b q p z o u e X A c s.mem v.state.mem ∧
        SameOutside (changes r p z o m n x.length (v.state.mem 11).toNat) s.mem v.state.mem := by
  intro x T B
  rw [ask] at plan
  obtain ⟨μ,ν,ans,h⟩ := acceptance hs full ask plan lay reserve args left pos rep base matrix clean
    live well site
  exact ⟨μ,ν,ans,h,uniform ans ask,h.priced,h.issued.exactLaw,ans.success,h.memoryLaw,
    h.answer (τ := Rect.cost hs),h.priced.resume,fun _ hv => h.exit hv⟩

/- Fixed machine images and the final memory reader. -/
#print axioms copyOps
#print axioms adapter
#print axioms copyProgram
#print axioms text
#print axioms tailProgram
#print axioms program
#print axioms localOps
#print axioms markText
#print axioms localText
#print axioms localProgram
#print axioms dispatchProgram
#print axioms output
#print axioms Boundary.host
#print axioms Boundary.coinGuest
#print axioms Boundary.coinHost
#print axioms Boundary.branchHost

/- Interface, adapter and exact placement. -/
#print axioms width_input
#print axioms width_factor
#print axioms width_exponent
#print axioms before_table
#print axioms rank_cap
#print axioms run_cap
#print axioms Layout.finish
#print axioms saved
#print axioms Reserved.survives
#print axioms copy_image
#print axioms copy_size
#print axioms copy_clean
#print axioms mem_copies
#print axioms copy_high
#print axioms copy_safe
#print axioms copy_exact
#print axioms copy_runs
#print axioms input_width
#print axioms ports
#print axioms transferred
#print axioms handoff
#print axioms adapter_runs
#print axioms deterministic
#print axioms size
#print axioms runs
#print axioms tail_image
#print axioms tail_length
#print axioms program_length
#print axioms embedded
#print axioms pure_eq
#print axioms terminal_le
#print axioms synchronize
#print axioms billed
#print axioms finish_placed
#print axioms Tail.output_eq
#print axioms Tail.next
#print axioms placed
#print axioms placed_exit

/- Composition, preservation and costs. -/
#print axioms Flow.pure_segment
#print axioms Flow.map_on
#print axioms Flow.postprocess
#print axioms join
#print axioms total
#print axioms Run.priced
#print axioms Run.visit
#print axioms Run.continues
#print axioms Run.resume
#print axioms Run.memoryLaw
#print axioms mem_writes
#print axioms Layout.registers
#print axioms Layout.high_eq
#print axioms Layout.above
#print axioms Layout.tables
#print axioms Layout.clean
#print axioms Layout.reply
#print axioms Run.prefix_frame
#print axioms Run.reply_eq
#print axioms Run.frame
#print axioms Run.result
#print axioms Run.jointLaw
#print axioms clip_zero
#print axioms absent
#print axioms Run.guestLaw
#print axioms Run.exit
#print axioms Run.high
#print axioms Run.malformed
#print axioms fee_eq
#print axioms budget_le_fee
#print axioms Tail.time
#print axioms ticks_le_cost
#print axioms budget_eq
#print axioms product_size
#print axioms address_bound
#print axioms additive
#print axioms fee_bound
#print axioms fee_mono
#print axioms Run.polynomial
#print axioms uniform
#print axioms Run.answer
#print axioms Run.encoded
#print axioms Run.bufferLaw
#print axioms acceptance
#print axioms release

/- Independent outer branch. -/
#print axioms local_size
#print axioms local_clean
#print axioms local_length
#print axioms mem_local
#print axioms mark_exact
#print axioms LocalResult.value
#print axioms local_exact
#print axioms local_runs
#print axioms dispatch_length
#print axioms stop_eq
#print axioms parts
#print axioms jump
#print axioms skip_le_price
#print axioms Skipped.segment
#print axioms Skipped.frame
#print axioms skip_placed
#print axioms padding
#print axioms rejected
#print axioms skip_bound
#print axioms Skipped.delivered
#print axioms enter_ask
#print axioms dispatch_ask
#print axioms dispatch

/- Physical boundary tests. -/
#print axioms Boundary.layout
#print axioms Boundary.entry
#print axioms Boundary.execute_case
#print axioms Boundary.Case.reply
#print axioms Boundary.decoded
#print axioms Boundary.score
#print axioms Boundary.scaled
#print axioms Boundary.noncanonical
#print axioms Boundary.equality
#print axioms Boundary.outside
#print axioms Boundary.Case.failed
#print axioms Boundary.truncated
#print axioms Boundary.wrongRank
#print axioms Boundary.badHeader
#print axioms Boundary.presentZero
#print axioms Boundary.branch_pc
#print axioms Boundary.coin_writer
#print axioms Boundary.coin_reply
#print axioms Boundary.coin_trial
#print axioms Boundary.mixed
#print axioms Boundary.branchSite
#print axioms Boundary.padEmpty
#print axioms Boundary.rejectPair

end CVPRelease.IssuedClip
