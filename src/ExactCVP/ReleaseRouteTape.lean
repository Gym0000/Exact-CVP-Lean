import ExactCVP.ReleaseRouteEvent
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseRouteTapeTests

/-!
# Charged decoding of flat, tagged route tapes

* `decode_record` reads the shape B, p, k in 201–203 and the exclusive
  record end in 20. It leaves the path word in 21 and mark address in 20.
* `decode_list` takes q, B, p, k, u, d, e in 200–206. It returns the paths
  at d and mark addresses at e, with the last physical record first.
  `Decoded.get` and `Decoded.lookup` identify the two cells at each index.
* `record_call` and `list_call` also work with arbitrary, untagged marks.
  `record_runs` and `list_runs` support a larger caller-selected window.
* `record_rate` and `list_rate` give the exact clocks and instruction bounds.
  `record_cost_le` and `list_cost_le` bound the logarithmic charges.

The first load of a block saves its side bit. The next p loads append
group bits from high to low, after which one more doubling appends the
saved side. Thus the lowest digit is innermost. No mark is addressed by
any executed instruction. All loop guards, exits and transfers are charged.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem
open LinftySVP.Algorithm renaming Program → Prog, State → St, Instr → Ins, run → execute,
  instructionCost → charge

variable {W : Window} {code : Text} {m v w : Mem} {n q d e B p k u : ℕ}
  {E R A : Finset ℕ} {cost : ℕ → ℕ} {post : Mem → Prop}

/-- A composable library call together with its exact physical break point
and its resource and access guarantees in the surrounding program. -/
structure Certified (W : Window) (code : Text) (m : Mem) (n : ℕ) (E R A : Finset ℕ)
    (cost : ℕ → ℕ) (post : Mem → Prop) : Prop where
  runs : Runs W code m n E post
  writes : PrefixIn code m n E
  placed : ∀ (P : Prog) (s : St), s.mem = m → s.halted = false →
    At P s.pc (TapeRAM.image code s.pc) →
    ∃ z, execute P n s = PMF.pure z ∧ Returned W P s z (lowered code).size n E R ∧
      post z.mem ∧ Avoids P s n A ∧ z.time ≤ s.time + cost P.length ∧
      TapeRAM.PrefixSafe P s n (cost P.length) E

/-- Specializing the two proofs to the same code at PC zero identifies
their output memories. This is used only for uniqueness of witnesses. -/
theorem Checked.unique (x : Checked W code m v n E R) (y : Checked W code m w n E R)
    (pos : 0 < (lowered code).size) : v = w := by
  let s : St := { mem := m, pc := 0, halted := false, time := 0, peak := 0 }
  have atCode : At (TapeRAM.image code 0) s.pc (TapeRAM.image code s.pc) :=
    LinftySVP.Algorithm.Structured.At.self _
  obtain ⟨a, ax, av⟩ := x.placed (s := s) rfl atCode pos
  obtain ⟨b, other, bw⟩ := y.placed (s := s) rfl atCode pos
  rw [← av, ← bw, ax.unique other]

theorem Checked.certify (x : Checked W code m v n E R) (out : post v)
    (pos : 0 < (lowered code).size) (rd : Disjoint A (allowed R)) (wr : Disjoint A E)
    (price : ∀ l, W.unit l * n = cost l) : Certified W code m n E R A cost post := by
  refine ⟨x.toExactRun.runs out, x.writes, ?_⟩
  rintro P s rfl live placed
  obtain ⟨z, ret, mem⟩ := x.placed live placed pos
  have time := ret.span.time
  have resources := ret.resources
  rw [price] at time resources
  exact ⟨z, ret.span.run, ret, mem.symm ▸ out, ret.avoids rd wr, time, resources⟩

/-- One physical call returns the exact route for every choice of f,
including when the payload, group or inner digit list is empty. -/
theorem decode_record {t : Bits (recordBits B p k)}
    (lo : 256 < q) (args : RecordArgs m q B p k) (tags : Resident m q t) :
    Certified (recordWindow q B p k) recordText m (recordTicks p k)
      recordWrites (routeCells q B p k) (rg q B) (recordCost q B p k) (fun v =>
        Resident v q t ∧ ∀ {α : Type} (f : Bits B → α),
          RecordResult v q (RouteWord.route (readRecord p f k t))) := by
  obtain ⟨v, path, _⟩ := record_exact (fun _ => ()) (W := recordWindow q B p k)
    lo le_rfl record_wide args (tagged_on tags)
  have sep : Disjoint (rg q B) recordWrites := by
    apply Finset.disjoint_left.mpr
    simp only [mem_rg, recordWrites, Finset.mem_insert]
    intro x hx
    omega
  refine path.certify ⟨?_, ?_⟩ (by decide) (record_disjoint lo) sep (fun _ => record_cost_eq)
  · intro i
    exact (record_frame path.frame _ (by omega)).trans (tags i)
  · intro α f
    obtain ⟨_, other, result⟩ := record_exact f (W := recordWindow q B p k)
      lo le_rfl record_wide args (tagged_on tags)
    exact (path.unique other (by decide)).symm ▸ result

/-- One physical list call. Both output arrays are contiguous in time order.
For index i the address is q + recordBits B p k * (u - 1 - i). No initial
condition is imposed on scratch, control, or either output array. -/
theorem decode_list {t : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (args : Args m q d e B p k u)
    (tags : Resident m q t) :
    Certified (listWindow q d e B p k u) listText m (listTicks p k u)
      (listWrites d e u) (listCells q B p k u) (markCells q B p k u)
      (listCost q d e B p k u) (fun v =>
        Args v q d e B p k u ∧ Resident v q t ∧ ∀ {α : Type} (f : Bits B → α),
          Decoded v q d e (recordBits B p k) u (readList (readRecord p f k) u t)) := by
  obtain ⟨v, path, _⟩ := list_exact (fun _ => ()) lay list_room args (tagged_on tags)
  refine path.certify ⟨args.keep lay path.frame, ?_, ?_⟩ (by decide)
    (marks_disjoint lay.source) lay.mark_frame (fun _ => list_cost_eq)
  · intro i
    exact (lay.preserve path.frame _ (mem_rg.mpr ⟨by omega, by omega⟩)).trans (tags i)
  · intro α f
    obtain ⟨_, other, result⟩ := list_exact f lay list_room args (tagged_on tags)
    exact (path.unique other (by decide)).symm ▸ result

#print axioms recordText
#print axioms listText
#print axioms recordProgram
#print axioms listProgram
#print axioms recordTicks
#print axioms listTicks
#print axioms recordCost
#print axioms listCost
#print axioms decode_record
#print axioms decode_list

end CVPRelease.RouteTape
