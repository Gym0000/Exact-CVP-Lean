import ExactCVP.ReleaseSignedPrice
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseChunks
import ExactCVP.ReleaseFullTileBoundary
import ExactCVP.ReleaseFullTileSplit

/-!
# From original integer tables to the signed solver ABI

The fixed 232-instruction fragment uses the following runtime inputs.

* 100–102 hold the three source row counts, 103 holds d, and 104 holds T.
* 105–107 hold the three components of the block identifier.
* 108–110 hold the original row-major bases and 111 the first padding word.

The original tables lie above 256 and end at or below the padding start h.
They may alias each other. Padding occupies 3Td words and the signed arrays
occupy the next 3T² words. Both ranges can contain arbitrary old words.
The clean tail begins just after CA. No input limit on the PC, the initial
peak or the sizes of overwritten words is needed.

After 13 setup instructions, the three copies use a clamped row cursor and
a coordinate countdown. The next three calls all use Edge.tileText.
Each call includes five argument instructions. The padding bases are in
111, 120 and 121. The three signed bases are in 122–124. The solver receives
T in 210, the signed source in 254 and the start of the clean bank in 212.

* `runs` gives the library contract and `placed` gives the physical path.
* `Return.padded_at` exposes the intermediate live state before scoring.
* `Return.access_at` describes each indirect operation in the actual host.
* `physical` gives the solver input and uniform fee with no width ceiling
  premises beyond the coordinate bound. `Return.cost` accepts shared ceilings.
* `at_signed` handles an adjacent solver image without executing it.
* `Return.after_signed` uses its frame to preserve the index-lifting inputs.
-/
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


/-- Bit ceiling for the data locations and loop descriptors. The input bases
are at most h and every block number is below its source length. -/
def bitCeiling (a b c h T d : ℕ) :=
  let bits := VerifyBlock.bitCount
  max (bits a) (max (bits b) (max (bits c) (max (bits h) (max (bits T) (bits d)))))

theorem bitCeiling_eq (a b c h T d : ℕ) :
    bitCeiling a b c h T d = max a.size (max b.size (max c.size (max h.size (max T.size d.size)))) := by
  simp only [bitCeiling,VerifyBlock.bitCount_eq]
  rfl

theorem sizes (a b c h T d : ℕ) : Sizes a b c h T d (bitCeiling a b c h T d) := by
  rw [bitCeiling_eq]
  constructor <;> omega

/-- A single uniform fee for all block identifiers, independent of the
locations of the original tables below the scratch region. -/
def fee (a b c h T d w pc : ℕ) :=
  920*Nat.pow T 2*(d+1)*Nat.pow (scale w (bitCeiling a b c h T d) (VerifyBlock.bitCount pc)) 2

theorem fee_eq (a b c h T d w pc : ℕ) :
    fee a b c h T d w pc =
      920*T^2*(d+1)*(2*w+2*bitCeiling a b c h T d+pc.size+12)^2 := by
  rw [fee,VerifyBlock.bitCount_eq]
  rfl

/-- The prologue's public physical contract. The witness is shared by the
machine execution, the memory and placement proofs, and the time bill. -/
theorem physical (input : Input l w J g s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc)) :
    let source := src l.pad T d
    let dest := base l.pad T d
    let cost := fee a b c l.pad T d w s.pc
    ∃ t, Return H s t l w J g ∧ run H (ticks T d) s = PMF.pure t ∧
      t.pc = s.pc+232 ∧ t.halted = false ∧ WellFormed t ∧
      Original l J g t.mem ∧ Padded l.pad J g t.mem ∧
      BlockABI.SignedAt t.mem source (J.weights g).ab (J.weights g).bc (J.weights g).ca ∧
      t.mem 210 = (T : ℤ) ∧ t.mem 254 = (source : ℤ) ∧ t.mem 212 = (dest : ℤ) ∧
      Guest.Clean dest t.mem ∧
      Dock.Resident source dest (Edge.accWidth w d)
        (J.weights g).ab (J.weights g).bc (J.weights g).ca t.mem ∧
      PrefixIn text s.mem (ticks T d) (writes l.pad T d) ∧
      WritePrefix H s (ticks T d) (writes l.pad T d) ∧
      (∀ j ≤ ticks T d, ∀ z ∈ (run H j s).support,
        SameOutside (writes l.pad T d) s.mem z.mem ∧ Input l w J g z.mem) ∧
      ticks T d ≤ 184*T^2*(d+1) ∧ t.time ≤ s.time+cost ∧
      t.peak ≤ max s.peak (space s.mem) + 2*cost := by
  intro source dest
  dsimp only
  rw [fee_eq]
  obtain ⟨t,r⟩ := placed input live here
  have a0 := r.result
  have reg := a0.ptrs.dock
  exact ⟨t,r,r.run_eq,r.next,r.live,r.well_peak.1,a0.input.original,a0.padded,
    a0.resident.signed,reg.dim,reg.srcPtr,reg.basePtr,a0.input.clean,a0.resident,
    r.written,r.prefix_writes,fun _ hj _ hz => r.prefix_frame hj hz,
    r.cost (sizes ..) le_rfl⟩

/-- A second invocation on the same descriptors may start immediately,
with all old output words present. Both calls are charged. -/
theorem twice (input : Input l w J g s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc ++ code (s.pc+232))) :
    ∃ v t, Return H s v l w J g ∧ Return H v t l w J g ∧
      run H (ticks T d+ticks T d) s = PMF.pure t ∧ t.pc = s.pc+464 ∧
      t.time ≤ s.time + (charge a b c l.pad T d w s.pc).time +
        (charge a b c l.pad T d w (s.pc+232)).time := by
  obtain ⟨v,first⟩ := placed input live (Compile.placed_left here)
  have right := Compile.placed_right here
  rw [code_length,← first.next] at right
  obtain ⟨t,second⟩ := placed first.result.input first.live right
  refine ⟨v,t,first,second,by rw [first.resume,second.run_eq],?_,?_⟩
  · rw [second.next,first.next,Nat.add_assoc]
  · rw [← first.next]
    exact second.time_le.trans (Nat.add_le_add_right first.time_le _)

#print axioms Boundary.host
#print axioms pad_size
#print axioms src_eq
#print axioms accessLog_length
#print axioms Return.frame
#print axioms text
#print axioms code
#print axioms fee
#print axioms charge
#print axioms ticks
#print axioms runs
#print axioms placed
#print axioms Return.access_at
#print axioms Return.padded_at
#print axioms Return.after_signed
#print axioms polynomial
#print axioms at_signed
#print axioms twice
#print axioms physical
#print axioms Boundary.partial_block
#print axioms Boundary.zero_stride

end CVPRelease.FullTile
