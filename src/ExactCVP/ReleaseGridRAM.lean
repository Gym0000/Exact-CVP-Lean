import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseSetup
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGridRAMChecks

/-!
# Paid generation of the rectangular matrix grid

The fixed returning fragment has 96 instructions. It reads m, n, the
source address and the destination address from 210, 213, 211 and 212.
The source is the original array of signed canonical pairs in row order.
The two high ranges may be adjacent in either order. Only registers
20 through 37, control 256 and the output interval can be written.

* `scan_run` counts the magnitude bits of all 2mn words. `prepare_run`
  computes the header including the dyadic seed and squared multiplier.
* `fill_exact` stores the seed square, then executes exactly one pair
  update per transition. `schedule` specifies every indirect transfer.
* `runs`, `adjacent`, `public_run` and `placed_run` expose the component
  without a supplied bit bound. `release` shares a single witness across
  arbitrary placements, including the live breakpoint at instruction 76.
* `Placed.polynomial` and `intrinsic` charge against the original fields.
  `Result.decode` identifies the complete list used by the finite solver.
* `resident_run` and `resident_placed` accept a single pointer in 209
  to the original dimension-prefixed basis. The eight extra instructions
  also write 210 through 213. Output begins just after the last pair.
* `Boundary` checks the two empty dimensions, both adjacency orders,
  signed words, zero numerators, dirty memory and relocated continuations.
-/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Grid (entryBits)

variable {P : Program} {x : State} {s : Memory} {m n p d : ℕ} {A : Basis m n}

/-- No canonical pair can have two zero words. -/
theorem denominator_positive (data : WordsAt s p (fields A)) (i : Fin m) (j : Fin n) :
    0 < s (p+2*(i.val*n+j.val)+1) := by
  rw [(pair_at data i j).2]
  exact Int.natCast_pos.mpr (A i j).den_pos

theorem zero_bits_iff (A : Basis m n) : entryBits A = 0 ↔ m*n = 0 := by
  constructor
  · intro eq
    by_contra ne
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => ne (by rw [h, Nat.zero_mul])
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => ne (by rw [h, Nat.mul_zero])
    have pos := Nat.size_pos.mpr (A ⟨0,hm⟩ ⟨0,hn⟩).den_pos
    have bound := (Grid.entry_bounds A ⟨0,hm⟩ ⟨0,hn⟩).2
    omega
  · intro eq
    have nil : fields A = [] := List.length_eq_zero_iff.mp (by rw [fields_length, eq])
    rw [← fields_bits, nil]
    rfl

/-- Physical release theorem. The length of the log is the actual return
tick. The timing polynomial bounds it without padding the execution. -/
theorem release (src : 257 < p) (dst : 257 < d)
    (sep : Disjoint (rg p (2*(m*n))) (rg d (2*count m n (entryBits A))))
    (args : Args m n p d s) (data : WordsAt s p (fields A)) :
    let g := entryBits A
    let N := count m n g
    let W := window m n g p d
    let E := writes d N
    Runs W text s (ticks m n g) E (Result A p d) ∧
    ∃ u log, Certificate W A p d s u log ∧
      Steps W text s u log.length ∧ log.length ≤ ticks m n g ∧
      PrefixIn text s log.length E ∧ SameOutside E s u ∧
      WordsAt u d (pack (Grid.squares (Grid.matrixGrid A))) ∧
      (List.range N).map (pairValue u d) = GridSolve.widths A ∧
      ∀ (P : Program) (x : State), x.mem = s → x.halted = false → At P x.pc (code x.pc) →
        ∃ z, z.mem = u ∧ Placed W P x z A p d log ∧
        run P log.length x = PMF.pure z ∧ z.pc = x.pc+96 ∧ z.halted = false ∧
        WritePrefix P x log.length E ∧ Chunks.Follows P x log ∧
        log.filterMap id = reads p (fields A) ++ stores d (pack (output A)) ∧
        WriteBound P x log.length (tempBits W.hi W.width) ∧
        z.time ≤ x.time + charge W.hi (x.pc+96) W.width (ticks m n g) ∧
        z.peak ≤ max x.peak (LinftySVP.Algorithm.space s + extraSpace W.hi W.width N) ∧
        (∀ j ≤ log.length, ∀ v ∈ (run P j x).support, SameOutside E s v.mem) ∧
        ∀ fuel, run P (log.length+fuel) x = run P fuel z := by
  intro g N W E
  obtain ⟨u, log, cert⟩ := certificate (layout src dst sep) args data
  refine ⟨cert.runs, u, log, cert, cert.path.steps, cert.duration, cert.path.writes, cert.path.frame,
    cert.out.table, cert.out.decode, ?_⟩
  rintro P x rfl live here
  obtain ⟨z, eq, placed⟩ := cert.placed live here
  exact ⟨z, eq, placed, placed.law, placed.pc, placed.live, placed.frame, placed.accesses,
    cert.order, placed.temps, placed.time, placed.peak, placed.frame.frame, placed.resume⟩

/-- A closed cost corollary, with the width inferred from the canonical
encoding of the matrix pairs. Pointer magnitudes enter only by bit length. -/
theorem original_cost (src : 257 < p) (dst : 257 < d)
    (sep : Disjoint (rg p (2*(m*n))) (rg d (2*count m n (entryBits A))))
    (args : Args m n p d x.mem) (data : WordsAt x.mem p (fields A))
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    let w := (CVPBase.Encoding.encode (fields A)).length
    let a := DenomRAM.addrLen p + DenomRAM.addrLen d
    ∃ k z, run P k x = PMF.pure z ∧ z.pc = x.pc+96 ∧ z.halted = false ∧
      Result A p d z.mem ∧ k ≤ ticks m n w ∧ WriteBound P x k (tempBudget m n w a) ∧
      z.time ≤ x.time + timeBudget m n w a (DenomRAM.addrLen x.pc) ∧
      z.peak ≤ max x.peak (LinftySVP.Algorithm.space x.mem + spaceBudget m n w a) := by
  obtain ⟨log,z,h⟩ := placed_run src dst sep args data live here
  exact ⟨log.length,z,h.law,h.pc,h.live,h.cert.out,h.polynomial (intrinsic A)⟩

/-- The optional single-pointer entry also admits a bound with no
supplied dimensions, capacity, width, or destination pointer. Only
the pointer and PC bit lengths supplement the original matrix variables. -/
theorem resident_original (src : 257 < p) (base : x.mem 209 = (p : ℤ))
    (data : WordsAt x.mem p (Spec.basisFields A)) (live : x.halted = false)
    (here : At P x.pc (residentCode x.pc)) :
    let w := (CVPBase.Encoding.encode (fields A)).length
    let a := addrBudget m n w (DenomRAM.addrLen p + 1)
    let b := wordBound m n w
    let r := a + DenomRAM.addrLen x.pc + 105
    let T := 8 + ticks m n w
    ∃ k z, run P k x = PMF.pure z ∧ z.pc = x.pc+104 ∧ z.halted = false ∧
      Result A (p+2) (dest m n p) z.mem ∧ k ≤ T ∧ WriteBound P x k (2*(b+a+2)+1) ∧
      z.time ≤ x.time + (1+3*r+(b+r+3)*(b+r+3))*T ∧
      z.peak ≤ max x.peak (LinftySVP.Algorithm.space x.mem +
        (2*count m n w+24)*(a+(2*(b+a+2)+1)+1)) := by
  intro w a b r T
  obtain ⟨log,z,limit,law,pc,alive,out,_,_,_,_,_,_,_,_,small,time,peak,_⟩ :=
    resident_placed src base data live here
  let B := residentWindow m n (entryBits A) p
  have fit : entryBits A ≤ w := intrinsic A
  have num : count m n (entryBits A) ≤ count m n w := count_mono fit
  have tb : 8+ticks m n (entryBits A) ≤ T := Nat.add_le_add_left (ticks_mono fit) _
  have wb : B.width ≤ b := word_mono fit
  have endp : B.hi = p+(2+2*(m*n)+2*count m n (entryBits A)) := by
    change max (p+2+2*(m*n)) (dest m n p + 2*count m n (entryBits A)) = _
    unfold dest
    omega
  have addr : DenomRAM.addrLen B.hi ≤ a := by
    rw [endp]
    have := addr_plus p (2+2*(m*n)+2*count m n (entryBits A))
    unfold a addrBudget
    omega
  have control : DenomRAM.addrLen (max B.hi (x.pc+104)) ≤ r := by
    have := addr_max B.hi (x.pc+104)
    have := addr_plus x.pc 104
    unfold r
    omega
  have temp : tempBits B.hi B.width ≤ 2*(b+a+2)+1 := by
    unfold tempBits operandBits
    omega
  refine ⟨log.length,z,law,pc,alive,out,limit.trans tb,
    fun j hj v hv i fi d hd u hu => (small j hj v hv i fi d hd u hu).trans temp,
    time.trans ?_, peak.trans ?_⟩
  · dsimp only [charge]
    gcongr
  · unfold residentSpace
    gcongr

#print axioms text
#print axioms code
#print axioms wordBound
#print axioms ticks
#print axioms charge
#print axioms zero_bits_iff
#print axioms release
#print axioms original_cost
#print axioms resident_original

end CVPRelease.GridRAM
