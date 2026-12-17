import ExactCVP.ReleaseQueryRAM
import ExactCVP.ReleaseNetCall
import ExactCVP.ReleaseMoveDraw
import ExactCVP.ReleaseSvcRate
import ExactCVP.ReleaseIssuedBound
import ExactCVP.ReleaseIssuedBoundary
import ExactCVP.ReleaseIssuedExample

/-!
# One issued rectangular SVP query on the physical RAM

The caller enters after deciding to issue a call. Registers 230 through 235
contain m, n, b, q, r, e. The integer arrays at b and q represent e*A and D.
Register 204 points at the clean frontier p. Registers 222 and 226 hold
the signed multiplier and q. The two input arrays may overlap. The disjoint
field buffer at r may contain arbitrary data.

* `program pc S` places `QueryRAM.wireCode`, twelve setup instructions and
  one `Decode.code` in the same host. Its length is 252 + 16 * S.length.
* `runs` and `prologue_runs` give structured certificates. `build` exhibits
  both physical returns and the exact service entry. `Built.pre` covers
  the combined prefix at its actual count.
* `total` covers arbitrary execution-bounded guests. `Run.jointLaw` and
  `Run.observed` retain the guest state and distinguish rejection from
  a present zero vector. `Run.suffix` and `Run.store_on_path` recover the
  actual parsing steps and writes, including on rejected paths.
* `svp` specializes to a legal full query. `acceptance` and `release`
  connect the physical planner result to the actual prepared request.
  `Run.payload` exposes the resident arguments for later matrix arithmetic.
* `Boundary.fromDraw` starts at a fair tape draw and ends with a canonical
  shortest answer for a concrete guest. The other boundary tests use a
  signed rectangular matrix and include malformed guest output.

The interval ends at the live decoder return. The equality involving
`Plan.finish` describes a mathematical projection for later use. The
branch and the matrix-vector postprocessing are separate host work.
-/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program State WellFormed bits run execute)
open LinftySVP.Algorithm.Structured (At SameOutside)
open CVPRelease.Flow (Exit Segment)
open Simulation (Mark)
open Spec (Basis svpBits)
open MatVec (Mat)
open QueryRAM (inputBits)
open scoped ENNReal

variable {m n b q r p height T : ℕ} {e a : ℤ} {X : Mat m n} {D : Mat n n}
  {A Q : Basis m n} {H S : Program} {s : State} {ρ : ℝ}
  {tape : NetTape.Tape n height} {c : NetTape.Call m n} {μ : PMF (Exit Mark)}

/-- The wire charge uses the actual QueryRAM window. Only the prologue
is enlarged to its input polynomial, and the service keeps its exact price. -/
theorem Run.additive (h : Run H S s b q r p e a X D Q T μ) :
    let w := inputBits e X D
    let l := (svpBits Q).length
    price p s.pc S.length m n w (bits a) l T ≤
      QueryRAM.charge (p + QueryRAM.capacity m n w) (s.pc+125)
        (QueryRAM.width m n w) (QueryRAM.wireTicks m n w) +
      setupPoly p.size s.pc.size m n w (bits a) +
      Decode.price (frontier p l) p (s.pc+137) S.length l T := by
  obtain ⟨_,_,_,_,built,_⟩ := h.linked
  exact Nat.add_le_add_right (Nat.add_le_add_left (setup_poly built.encoded.fits _) _) _

/-- A single marked distribution supplies both the standalone guest law
and the returning optional coefficient law. The latter can be read through
the physical pointer in register 13. Rank, wire length, execution bounds,
all service descriptors and clean return are derived. -/
theorem release (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (ask : NetTape.prepare A height tape = .ask c)
    (plan : MovePlan.Output A q s.mem (NetTape.prepare A height tape))
    (lay : Layout b q r p m n) (args : QueryRAM.Args b q r m n e s.mem)
    (left : Edge.TableAt s.mem b X) (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (base : s.mem 204 = (p : ℤ)) (matrix : s.mem 226 = (q : ℤ)) (clean : Guest.Clean p s.mem)
    (live : s.halted = false) (well : WellFormed s) (pl : At H s.pc (program s.pc S)) :
    let x := svpBits c.query
    let T := Rect.cost hs n x.length
    let w := inputBits e X c.change
    let budget := price p s.pc S.length m n w (bits c.multiplier) x.length T
    ∃ μ, Answered H S s b q r p e X A height c (Rect.cost hs) μ ∧
      budget ≤ allowance S (Rect.cost hs) A X e height p s.pc ∧
      Segment H s budget μ ∧ μ.map Simulation.result = execute S x (T+1) ∧
      Segment H s budget (μ.map (readExit n)) ∧
      (μ.map (readExit n)).map Exit.value = Decode.kernel S x T n ∧
      (μ.map (readExit n)).map (fun y => (NetTape.Plan.ask c).finish y.value) =
        NetTape.answer (NetCall.service S (Rect.cost hs)) (.ask c) ∧
      (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | Decode.Success c.query (dst p x.length) y} ∧
      (∀ N ≥ budget, run H N s = μ.bind (fun y => run H (N-y.ticks) y.state)) ∧
      ∀ y ∈ μ.support, y.ticks ≤ budget ∧ y.state ∈ (run H y.ticks s).support ∧
        y.state.pc = s.pc + (program s.pc S).length ∧ y.state.halted = false ∧
        WellFormed y.state ∧ y.state.time ≤ s.time + budget ∧
        y.state.peak ≤ s.peak + 2*budget ∧
        Retained b q r p w c.multiplier X c.change c.query y.state.mem ∧
        SameOutside (writes r p m n x.length (y.state.mem 11).toNat) s.mem y.state.mem := by
  rw [ask] at plan
  obtain ⟨μ,h⟩ := acceptance hs full ask plan lay args left pos rep base matrix clean live well pl
  have ex := h.execution
  obtain ⟨seg,law⟩ := ex.registerLaw
  exact ⟨μ,h,h.bound ask,ex.priced,ex.exactLaw,seg.weaken (ticks_le_price ..),
    law,by rw [ex.projection]; exact h.answer,h.success,ex.priced.resume,fun _ hy => ex.exit hy⟩

#print axioms deterministic
#print axioms size
#print axioms wire_length
#print axioms setup_length
#print axioms mem_changes
#print axioms setup_frame
#print axioms source_of_same
#print axioms Layout.high
#print axioms Layout.query
#print axioms Layout.encoder
#print axioms Layout.tail_clean
#print axioms Layout.ports
#print axioms place_wire
#print axioms Built.pc
#print axioms Built.law
#print axioms Built.frame
#print axioms charge_ge
#print axioms address_bound
#print axioms setup_poly
#print axioms Run.segment
#print axioms Run.priced
#print axioms Run.exactLaw
#print axioms mem_writes
#print axioms Layout.keep
#print axioms encoded_of_same
#print axioms finish_eq
#print axioms Run.read_eq
#print axioms Run.projection
#print axioms frontier_mono
#print axioms Boundary.layout
#print axioms Boundary.entry
#print axioms Boundary.long
#print axioms Boundary.room
#print axioms Boundary.Case.none
#print axioms Boundary.full
#print axioms Boundary.drawLayout
#print axioms Boundary.askLayout
#print axioms Boundary.sites
#print axioms QueryRAM.wireCode
#print axioms saveOps
#print axioms addressOps
#print axioms prologue
#print axioms text
#print axioms setup
#print axioms Decode.code
#print axioms program
#print axioms program_length
#print axioms setup_eq
#print axioms prologue_exact
#print axioms prologue_placed
#print axioms start
#print axioms build
#print axioms runs
#print axioms Built.pre
#print axioms total
#print axioms Run.jointLaw
#print axioms Run.registerLaw
#print axioms Run.observed
#print axioms Run.payload
#print axioms Run.exit
#print axioms Run.additive
#print axioms Run.polynomial
#print axioms Run.suffix
#print axioms Run.store_on_path
#print axioms svp
#print axioms acceptance
#print axioms release
#print axioms Boundary.noncanonical
#print axioms Boundary.truncated
#print axioms Boundary.wrongRank
#print axioms Boundary.badHeader
#print axioms Boundary.actualAsk
#print axioms Boundary.fromDraw

end CVPRelease.Issued
