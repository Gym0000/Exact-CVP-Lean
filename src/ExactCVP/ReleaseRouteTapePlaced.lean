import ExactCVP.ReleaseRouteTapeMarks

/-! # Exact execution in any caller, with no mark accesses

Besides the read and write bounds, the instruction-level certificate
excludes marks from all addressed memory. Changing those cells in any
supported intermediate state cannot affect that instruction's operands,
effective addresses, target or bit price.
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

variable {W : Window} {P : Prog} {s z : St} {v : Mem} {t : Text}
  {n l q d e B p k u : ℕ} {E R A : Finset ℕ} {α : Type}

/-- An arbitrary physical placement with live fall-through. -/
structure Returned (W : Window) (P : Prog) (s z : St) (l n : ℕ) (E R : Finset ℕ) : Prop where
  pc : z.pc = s.pc + l
  live : z.halted = false
  span : Span W P.length P s z n
  frame : SameOutside E s.mem z.mem
  access : Accesses P s n (allowed R) E

theorem Checked.placed (path : Checked W t s.mem v n E R) (live : s.halted = false)
    (placed : At P s.pc (TapeRAM.image t s.pc)) (pos : 0 < (lowered t).size) :
    ∃ z, Returned W P s z (lowered t).size n E R ∧ z.mem = v := by
  obtain ⟨z, mem, pc, running, span⟩ := path.steps s rfl
  have run := span P live placed P.length (Pilot.B.drawPlacement_end placed pos)
  exact ⟨z, ⟨pc, running live, run, mem.symm ▸ path.frame,
    path.reads P s rfl live placed, path.writes P s rfl live placed⟩, mem⟩

theorem Returned.resume (h : Returned W P s z l n E R) (fuel : ℕ) :
    execute P (n+fuel) s = execute P fuel z := by
  rw [LinftySVP.Algorithm.run_add, h.span.run, PMF.pure_bind]

/-- All prefixes are live, satisfy the frame, and are charged against the
actual caller's initial clock and sparse storage baseline. -/
theorem Returned.resources (h : Returned W P s z l n E R) :
    TapeRAM.PrefixSafe P s n (W.unit P.length * n) E := by
  have call : TapeRAM.Call W P s n l E (PMF.pure ()) (fun _ => z) :=
    ⟨by rw [PMF.pure_map]; exact h.span.run, fun _ => h.pc, fun _ => h.live,
      fun _ => h.span.time, h.span.prefix, h.access.2⟩
  exact call.prefix_resources

def Avoids (P : Prog) (s : St) (n : ℕ) (A : Finset ℕ) : Prop :=
  AtSteps P n s fun m i =>
    (∀ a ∈ A, a ∉ memoryAddresses m i) ∧
    ∀ w, SameOutside A m w → operands w i = operands m i ∧
      memoryAddresses w i = memoryAddresses m i ∧ writeTarget w i = writeTarget m i ∧
      charge w i = charge m i

theorem address_cases (m : Mem) (i : Ins) (a : ℕ) :
    a ∈ memoryAddresses m i → a ∈ sources m i ∨ writeTarget m i = some a := by
  cases i <;> simp [memoryAddresses, sources, writeTarget, eq_comm] <;> tauto

theorem Returned.avoids (h : Returned W P s z l n E R) (rd : Disjoint A (allowed R))
    (wr : Disjoint A E) : Avoids P s n A := by
  intro j hj y hy live i fetch
  have read := h.access.1 j hj y hy live i fetch
  have write := h.access.2 j hj y hy live i fetch
  constructor
  · intro a ha touched
    rcases address_cases y.mem i a touched with source | target
    · exact Finset.disjoint_left.mp rd ha (read a source)
    · exact Finset.disjoint_left.mp wr ha (write a target)
  · intro w frame
    exact TapeRAM.sources_sound fun a ha =>
      frame a (Finset.disjoint_left.mp rd.symm (read a ha))

theorem Layout.mark_frame (lay : Layout q d e (recordBits B p k) u) :
    Disjoint (markCells q B p k u) (listWrites d e u) := by
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨i, hi, mem⟩ := mem_markCells.mp hx
  rw [mem_rg, markStart] at mem
  have next : u-1-i+1 ≤ u := by omega
  have bound := Nat.mul_le_mul_left (recordBits B p k) next
  rw [Nat.mul_succ] at bound
  have mark : B ≤ recordBits B p k := by rw [recordBits_eq]; omega
  have source : x ∈ rg q (recordBits B p k*u) := mem_rg.mpr ⟨by omega, by omega⟩
  have lo := lay.source
  rw [listWrites, Finset.mem_union, mem_work]
  exact not_or.mpr ⟨by omega, Finset.disjoint_left.mp lay.separate source⟩

theorem record_placed (f : Bits B → α) {tape : Bits (recordBits B p k)}
    (lo : 256 < q) (hi : q+recordBits B p k ≤ W.hi) (wide : (k+1)*(p+1) ≤ (W.env 0).width)
    (args : RecordArgs s.mem q B p k) (tags : TaggedOn s.mem q tape (routeCells q B p k))
    (live : s.halted = false) (placed : At P s.pc (recordProgram s.pc)) :
    ∃ z, Returned W P s z 27 (recordTicks p k) recordWrites (routeCells q B p k) ∧
      RecordResult z.mem q (RouteWord.route (readRecord p f k tape)) ∧
      Avoids P s (recordTicks p k) (rg q B) := by
  obtain ⟨v, path, result⟩ := record_exact f lo hi wide args tags
  obtain ⟨z, ret, mem⟩ := path.placed live placed (by decide)
  refine ⟨z, ret, mem.symm ▸ result, ret.avoids (record_disjoint lo) ?_⟩
  apply Finset.disjoint_left.mpr
  simp only [mem_rg, recordWrites, Finset.mem_insert]
  intro x hx
  omega

theorem list_placed (f : Bits B → α) {tape : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (h : Room W q d e B p k u)
    (args : Args s.mem q d e B p k u) (tags : TaggedOn s.mem q tape (listCells q B p k u))
    (live : s.halted = false) (placed : At P s.pc (listProgram s.pc)) :
    ∃ z, Returned W P s z 47 (listTicks p k u) (listWrites d e u) (listCells q B p k u) ∧
      Decoded z.mem q d e (recordBits B p k) u (readList (readRecord p f k) u tape) ∧
      Avoids P s (listTicks p k u) (markCells q B p k u) := by
  obtain ⟨v, path, result⟩ := list_exact f lay h args tags
  obtain ⟨z, ret, mem⟩ := path.placed live placed (by decide)
  exact ⟨z, ret, mem.symm ▸ result, ret.avoids (marks_disjoint lay.source) lay.mark_frame⟩

#print axioms Returned.resources
#print axioms record_placed
#print axioms list_placed

end CVPRelease.RouteTape
