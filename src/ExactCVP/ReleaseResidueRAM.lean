import ExactCVP.ReleaseNetTape
import ExactCVP.ReleasePickTicket
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseResidueRAMSpace
import ExactCVP.ReleaseResidueRAMCandidate

/-!
# One physical movement residue draw

`residueText` is a fixed 59-instruction deterministic returning fragment.
The caller supplies n, H, the actual positive modulus, tape base and output
base in 210, 211, 221, 223 and 225 respectively. All of 210 through 225 stay
resident. The tag convention is 1 for false and 2 for true. The tape occupies
n*(H+17) high cells. The output occupies n cells separate from the tape,
the ABI and the ten scratch cells 20–24, 200–203 and 256.

* `runs` supplies the standalone Compose.Runs contract. `residue_runs` accepts
  a caller window. Neither requires initialized scratch or output cells.
* `execution` certifies a single physical return, its clock, ordered accesses,
  actual prices, sparse space, prefix frame and operand widths. The final
  descriptor contains the tape base, bit count, product and selected word
  in 200, 201, 202 and 203 respectively.
* `atBins_runs` and `tape_runs` identify the stored words with the argument
  of the valid-bin request. `Boundary.composite` uses the actual offset,
  multiplier and candidate at height zero.
* Compile Word, Text, Power, Prepare, Attempt, Digit, Emit, Runs, Trace, Cost,
  Round, Front, Order, Widths, Frame, Space, Bins, Boundary, Candidate and
  finally this file, all with the ReleaseResidueRAM stem.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

/-- The only indirect loads are the initial consecutive tags. In particular
neither a rejection nor a leading zero can cause an additional load. -/
theorem Execution.loaded_iff (f : Execution w P s z p src dst x) (a : ℕ) (t : ℤ) :
    Ticket.Loaded P s (ticks p x) a t ↔
      src ≤ a ∧ a < src + Nat.clog 2 (p^n) ∧ t = s.mem a := by
  have addresses : a ∈ (reads src p x).map Prod.fst ↔
      src ≤ a ∧ a < src + Nat.clog 2 (p^n) := by
    rw [reads_addresses, List.mem_range'_1]
    rfl
  have live (v : ℤ) (load : Ticket.Loaded P s (ticks p x) a v) :
      src ≤ a ∧ a < src + Nat.clog 2 (p^n) ∧ v = s.mem a := by
    have mem := (f.toPlaced.trace.loaded_iff a v).mp load
    obtain ⟨lo, hi⟩ := addresses.mp (List.mem_map_of_mem (f := Prod.fst) mem)
    obtain ⟨k, hk, y, hy, _, _, _, _, _, eq⟩ := load
    have away : a ∉ writes dst n := by
      have hw : Nat.clog 2 (p^n) ≤ n*(H+17) := width_le n f.small
      have ha := f.bounds.tape (j := a-src) (by omega)
      rwa [Nat.add_sub_of_le lo] at ha
    exact ⟨lo, hi, eq.symm.trans (f.toPlaced.during hk.le hy a away)⟩
  refine ⟨live t, ?_⟩
  rintro ⟨lo, hi, rfl⟩
  obtain ⟨⟨a', v⟩, h, e⟩ := List.mem_map.mp (addresses.mpr ⟨lo, hi⟩)
  change a' = a at e
  subst a'
  have load := (f.toPlaced.trace.loaded_iff a v).mpr h
  rwa [← (live v load).2.2]

/-- Direct form for a caller holding the ABI words and a resident block. -/
theorem draw_runs (hp : 0 < p) (small : p < 2 ^ (H+17)) (l : Layout n H src dst)
    (count : m 210 = (n : ℤ)) (height : m 211 = (H : ℤ)) (modulus : m 221 = (p : ℤ))
    (source : m 223 = (src : ℤ)) (target : m 225 = (dst : ℤ))
    (tags : TapeRAM.Resident m src x) :
    RSA.RAM.Lib.Compose.Runs (window n H src dst) residueText m
      (33 + 13*n + 16*(n*(H+17))) (writes dst n) (fun u =>
        (∀ i : Fin n, u (dst+i.val) = ((Residue.paddedDraw n p H 1 x i).val : ℤ)) ∧
        u 202 = ((p^n : ℕ) : ℤ) ∧ u 201 = ((p^n-1).size : ℤ) ∧
        u 203 = (accepted p x : ℤ) ∧ (∀ a, 210 ≤ a → a ≤ 225 → u a = m a) ∧
        TapeRAM.Resident u src x) := by
  have e : Entry m p src dst x :=
    ⟨count, height, modulus, source, target, Draw.tagged_ofFn_iff.mpr tags⟩
  apply (runs hp small l e).result
  intro u fr r
  exact ⟨r.cells, r.total, by rw [r.len, width_eq n hp], r.chosen,
    fun a lo hi => fr a (l.abi lo hi), Draw.tagged_ofFn_iff.mp r.tags⟩

/-- The same states and opcodes witness the price sum, ordered stores,
minimal frame, written-value bound and space bound. -/
structure Physical (P : LinftySVP.Algorithm.Program) (s z : LinftySVP.Algorithm.State)
    (p src dst : ℕ) (x : Tape n H) : Prop
    extends Execution (window n H src dst) P s z p src dst x where
  returned : LinftySVP.Algorithm.run P (ticks p x) s = PMF.pure z
  prefixIn : PrefixIn residueText s.mem (ticks p x) (writes dst n)
  frame : SameOutside (writes dst n) s.mem z.mem
  loads : Ticket.Executed P (writes dst n) s (ticks p x) (reads src p x)
  preserved : ∀ j ≤ ticks p x, ∀ v ∈ (LinftySVP.Algorithm.run P j s).support,
    Entry v.mem p src dst x ∧ ∀ a, 210 ≤ a → a ≤ 225 → v.mem a = s.mem a
  safe : TapeRAM.PrefixSafe P s (ticks p x) (timeCap n H src dst s.pc) (writes dst n)
  operands : LinkedBounds.PrefixBounds P s (ticks p x) (window n H src dst).hi
    (dataWidth (window n H src dst))
  width_le : dataWidth (window n H src dst) ≤ operandCap n H src dst
  time : z.time ≤ s.time + timeCap n H src dst s.pc
  prices : ∃ q ops, Trace P s z (ticks p x) (window n H src dst).hi
      (dataWidth (window n H src dst)) q ops ∧ Stores p dst x q ops ∧
    z.time = s.time + ∑ j ∈ Finset.range (ticks p x),
      LinftySVP.Algorithm.instructionCost (q j).mem (ops j) ∧
    (∀ a, a ∈ writes dst n ↔ ∃ j < ticks p x, writeTarget (q j).mem (ops j) = some a) ∧
    (∀ j < ticks p x, ∀ a, writeTarget (q j).mem (ops j) = some a →
      LinftySVP.Algorithm.bits ((q (j+1)).mem a) ≤ 2*operandCap n H src dst + 1) ∧
    (∀ j ≤ ticks p x, (q j).peak ≤ max s.peak (LinftySVP.Algorithm.space s.mem +
      (n+10)*(3*operandCap n H src dst + 2)))

/-- One paid physical return, with no conditions on primality, the old
destination, low scratch, initial time or initial peak. -/
theorem execution (hp : 0 < p) (small : p < 2 ^ (H+17)) (l : Layout n H src dst)
    (e : Entry s.mem p src dst x) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered residueText) s.pc)) :
    ∃ z, Physical P s z p src dst x ∧ z.pc = s.pc + 59 ∧ z.halted = false ∧
      (∀ i : Fin n, z.mem (dst+i.val) = ((Residue.paddedDraw n p H 1 x i).val : ℤ)) ∧
      (∀ a t, Ticket.Loaded P s (ticks p x) a t ↔
        src ≤ a ∧ a < src + Nat.clog 2 (p^n) ∧ t = s.mem a) ∧
      (∀ E, PrefixIn residueText s.mem (ticks p x) E ↔ writes dst n ⊆ E) := by
  obtain ⟨z, f⟩ := residue_placed hp small l.bounds e live code
  refine ⟨z, ?_, f.pc, f.live, f.result.cells, f.loaded_iff, f.prefix_iff⟩
  obtain ⟨q, ops, tr⟩ := f.priced
  have cap := cost_bound n H src dst s.pc
  have wide := width_bound n H src dst
  refine ⟨f, f.toPlaced.returned, f.toPlaced.prefixIn, f.toPlaced.frame, f.toPlaced.trace,
    fun _ hj _ hv => f.resident hj hv, f.resources cap, tr.bounds, wide,
    f.charge.2.2.trans (Nat.add_le_add_left cap _), q, ops, tr, f.stores tr,
    tr.toPriceTrace.time, f.exact_writes tr, ?_, ?_⟩
  · intro j hj a hit
    exact (f.written tr hj hit).trans (by omega)
  · intro j hj
    exact (f.peak tr hj).trans (max_le_max le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))

-- Executable text and the one-attempt reference.
#print axioms powerInit
#print axioms multiply
#print axioms powerLoop
#print axioms powerText
#print axioms predecessor
#print axioms Setup.sizeText
#print axioms route
#print axioms prepare
#print axioms Draw.packText
#print axioms compareWord
#print axioms keep
#print axioms reject
#print axioms choose
#print axioms attempt
#print axioms digitInit
#print axioms putDigit
#print axioms digitLoop
#print axioms emit
#print axioms residueText
#print axioms image
#print axioms Residue.paddedDraw
#print axioms accepted
#print axioms width
#print axioms branchTicks
#print axioms storeTick
#print axioms reads
#print axioms ticks
#print axioms window
#print axioms timeCap
#print axioms readBack

-- Contracts, resource guarantees, integration and boundary paths.
#print axioms clean
#print axioms text_size
#print axioms runs
#print axioms draw_runs
#print axioms residue_prefix
#print axioms execution
#print axioms Execution.resume
#print axioms Execution.exact_writes
#print axioms Execution.stores
#print axioms Execution.loaded_iff
#print axioms Result.success
#print axioms Result.rejected
#print axioms width_bound
#print axioms cost_bound
#print axioms atBins_runs
#print axioms tape_runs
#print axioms unit_modulus
#print axioms zero_rank
#print axioms Boundary.equality_rejects
#print axioms Boundary.overflow_rejects
#print axioms Boundary.leading_zero
#print axioms Boundary.placed_leading
#print axioms Boundary.composite
#print axioms Boundary.zero_extension
#print axioms Boundary.placed_rejection

end CVPRelease.ResidueRAM
