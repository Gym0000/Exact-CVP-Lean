import ExactCVP.ReleaseCycleRun
import ExactCVP.ReleaseShiftBlock
import ExactCVP.ReleaseDockBoundary

/-!
# Docking signed input at the live head of the search cycle

`code pc` places the 244-instruction ShiftBlock image and 18 straight-line
instructions. The only incoming scalar words are the dimension in 210, the
signed source in 254 and the encoding base in 212. The setup reads the
computed padded side from 211 and the multiplier length from 249.

* `physical` starts with raw signed tables in any live host. `cycle` also
  projects the placement of an immediately following Cycle.code. Neither
  theorem executes an instruction of that continuation.
* `runs` and `Return.library` give Compose.Runs certificates. `Return.split`
  exposes the actual shift exit and exact operand-dependent suffix bill.
  `Return.pure_at` and `Return.first_entry` locate the deterministic return.
* `Ready.registers` gives all descriptor equations. Registers 200 and 204
  hold the same address for the initial tape and later wires. Their common base is
  after the fields. The whole tail starting at the field buffer stays zero.
* `Return.resources`, `polynomial` and `bank_size` bound the charges, words
  and addresses. `offset`, `addresses_mono`, `Ready.ceiling` and
  `source_disjoint` support relocation and repeated use.
* `Boundary.singleton`, `Boundary.zero_width`, `Boundary.mixed` and `twice`
  exercise adjacency, dirty registers, width zero and buffer reuse.
-/

namespace CVPRelease.Dock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {H Z : Program} {s t : State} {src base N w k : ℕ} {A B C : HighBits.Edge N}

/-- The raw entry contract. No precomputed widths, auxiliary pointers, clock
invariant, guest specification or initialized scratch words are required.
The ticks k and clock difference describe the same physical run. -/
theorem physical (pos : 0 < N) (hs : 258 ≤ src) (ordered : src + 3*N*N ≤ base)
    (dim : s.mem 210 = (N : ℤ)) (source : s.mem 254 = (src : ℤ))
    (dest : s.mem 212 = (base : ℤ)) (input : BlockABI.SignedAt s.mem src A B C)
    (fa : ∀ i j, bits (A i j) ≤ w) (fb : ∀ i j, bits (B i j) ≤ w)
    (fc : ∀ i j, bits (C i j) ≤ w) (clean : Guest.Clean base s.mem)
    (live : s.halted = false) (here : Guest.Placed H s.pc (code s.pc)) :
    let x := encode A B C
    let h := height x
    let D := dst base N
    let q := p base N h
    let F := bank base N h
    let cap := charge base N w s.pc
    ∃ t k, Return H s t k src base w A B C ∧
      Clear.Path H s t k (t.time-s.time) (writes base N) ∧
      run H k s = PMF.pure t ∧ t.pc = s.pc + (code s.pc).length ∧
      t.halted = false ∧ WellFormed t ∧
      WalkInit.Input t.mem x base D q q F ∧ VoteEnter.Layout N (padSize N h) base D q F ∧
      BlockABI.SignedAt t.mem src A B C ∧ BlockABI.Encoded t.mem base x ∧
      Guest.Clean F t.mem ∧ Guest.Clean D t.mem ∧
      PrefixIn text s.mem k (writes base N) ∧ SameOutside (writes base N) s.mem t.mem ∧
      k ≤ cap.ticks ∧ t.time ≤ s.time + cap.time ∧
      (∀ j ≤ k, ∀ z ∈ (run H j s).support, Prefix s z src base w A B C) ∧
      (∀ j < k, ∀ z ∈ (run H j s).support, s.pc ≤ z.pc ∧ z.pc < s.pc+262) ∧
      ∀ b ≥ k, run H b s = run H (b-k) t := by
  intro x h D q F cap
  have a := resident pos hs ordered dim source dest input fa fb fc clean
  obtain ⟨z,j,r⟩ := placed a live here
  exact ⟨z,j,r,r.path,r.run_eq,by rw [code_length, r.next],r.live,r.well,
    r.result.input,r.result.layout,r.result.shifted.source,r.result.shifted.encoded,
    r.result.input.clean,r.result.unused,r.written,r.frame,r.count,r.time_le,
    fun _ hj _ hz => r.prefix_at hj hz, fun _ hj _ hz => r.pc_at hj hz,
    fun _ enough => r.resume_sub enough⟩

/-- Direct handoff when the cycle image has already been placed. The
decision program Z is arbitrary. Its first enclosing cycle instruction
is accounted for solely by the continuation. -/
theorem cycle (pos : 0 < N) (hs : 258 ≤ src) (ordered : src + 3*N*N ≤ base)
    (dim : s.mem 210 = (N : ℤ)) (source : s.mem 254 = (src : ℤ))
    (dest : s.mem 212 = (base : ℤ)) (input : BlockABI.SignedAt s.mem src A B C)
    (fa : ∀ i j, bits (A i j) ≤ w) (fb : ∀ i j, bits (B i j) ≤ w)
    (fc : ∀ i j, bits (C i j) ≤ w) (clean : Guest.Clean base s.mem)
    (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc ++ Cycle.code (s.pc+262) Z)) :
    let x := encode A B C
    let h := height x
    let D := dst base N
    let q := p base N h
    let F := bank base N h
    ∃ t k, Return H s t k src base w A B C ∧
      Guest.Placed H t.pc (Cycle.code t.pc Z) ∧ t.halted = false ∧ WellFormed t ∧
      WalkInit.Input t.mem x base D q q F ∧ VoteEnter.Layout N (padSize N h) base D q F ∧
      H[t.pc]? = some (.const 243 0) ∧ t.mem 243 = s.mem 243 ∧ t.mem 219 = s.mem 219 := by
  intro x h D q F
  obtain ⟨y,j,r,pl⟩ := at_cycle (resident pos hs ordered dim source dest input fa fb fc clean)
    live here
  exact ⟨y,j,r,pl,r.live,r.well,r.result.input,r.result.layout,r.unspent pl⟩

/-- One bound for varying bases and entry PCs. Only the bit lengths of these
addresses enter the cubic factor. The frame and the memory certificate refer
to the actual endpoint at the smaller, realized instruction count. -/
theorem Return.uniform_cost (r : Return H s t k src base w A B C)
    {B' L : ℕ} (hb : base.size ≤ B') (hl : s.pc.size ≤ L) :
    let d := w + N.size + B' + L + 6
    let cost := 34560*N^2*d^3
    k ≤ 216*N^2*d ∧ t.time ≤ s.time + cost ∧
    (WellFormed s → t.peak ≤ s.peak + 2*cost) ∧
    (bank base N (height (encode A B C))).size ≤ B' + 3*w + 9*N.size + 43 ∧
    ∀ j ≤ k, ∀ z ∈ (run H j s).support,
      SameOutside (writes base N) s.mem z.mem ∧ BlockABI.SignedAt z.mem src A B C ∧
      (∀ i, z.mem i = s.mem i ∨ bits (z.mem i) ≤ 24*d) := by
  intro d cost
  have pay := polynomial r.entry.pos hb hl w
  have res := r.resources hb hl
  rw [scale_eq] at pay res
  have time : t.time ≤ s.time + cost := r.time_le.trans (Nat.add_le_add_left pay.2 _)
  refine ⟨r.count.trans pay.1, time, ?_, res.2.2.1, ?_⟩
  · intro wf
    have mem : t ∈ (run H k s).support := by rw [r.run_eq, PMF.mem_support_pure_iff]
    exact (peak_le_initial_plus_twice_elapsed H k s t wf mem).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr time)) _)
  · intro j hj z hz
    obtain ⟨pre,_,_,words⟩ := res.2.2.2 j hj z hz
    exact ⟨pre.frame, pre.resident.signed, fun i => (words i).imp_right And.right⟩

#print axioms ShiftBlock.program
#print axioms ops
#print axioms setup
#print axioms text
#print axioms setupCode
#print axioms setupCode_eq
#print axioms code
#print axioms dst
#print axioms p
#print axioms reserve
#print axioms bank
#print axioms window
#print axioms ticks
#print axioms charge
#print axioms uniform
#print axioms deterministic
#print axioms code_length
#print axioms bank_size
#print axioms relative_width
#print axioms setup_runs
#print axioms runs
#print axioms placed
#print axioms Return.library
#print axioms Return.split
#print axioms Return.accesses
#print axioms Return.first_entry
#print axioms Return.resources
#print axioms Return.uniform_cost
#print axioms physical
#print axioms cycle
#print axioms Boundary.singleton
#print axioms Boundary.zero_width
#print axioms Boundary.mixed
#print axioms twice

end CVPRelease.Dock
