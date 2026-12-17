import ExactCVP.ReleaseRouteTapeCost

/-! # Contracts with a single physical result for every mark decoder -/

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

variable {W : Window} {P : Prog} {s z v : St} {m : Mem}
  {q d e B p k u n l : ℕ} {E R : Finset ℕ}

theorem Returned.unique (a : Returned W P s z l n E R) (b : Returned W P s v l n E R) :
    z = v := by
  have hit : z ∈ (execute P n s).support := by
    rw [a.span.run]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  rw [b.span.run] at hit
  exact (PMF.mem_support_pure_iff ..).mp hit

/-- The exact write bound on all prefixes, without an assumption on mark cells. -/
theorem record_prefix {t : Bits (recordBits B p k)}
    (lo : 256 < q) (args : RecordArgs m q B p k) (tags : TaggedOn m q t (routeCells q B p k)) :
    PrefixIn recordText m (recordTicks p k) recordWrites := by
  obtain ⟨_, h, _⟩ := record_exact (fun _ => ()) (W := recordWindow q B p k) lo le_rfl
    record_wide args tags
  exact h.writes

theorem list_prefix {t : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (args : Args m q d e B p k u)
    (tags : TaggedOn m q t (listCells q B p k u)) :
    PrefixIn listText m (listTicks p k u) (listWrites d e u) := by
  obtain ⟨_, h, _⟩ := list_exact (fun _ => ()) lay list_room args tags
  exact h.writes

/-- The same physical state works for all functions of the mark, with no
hypothesis on its physical contents. The bit cost includes relocated jumps. -/
theorem record_call {t : Bits (recordBits B p k)}
    (lo : 256 < q) (args : RecordArgs s.mem q B p k)
    (tags : TaggedOn s.mem q t (routeCells q B p k)) (live : s.halted = false)
    (placed : At P s.pc (recordProgram s.pc)) :
    ∃ z, Returned (recordWindow q B p k) P s z 27 (recordTicks p k)
        recordWrites (routeCells q B p k) ∧
      (∀ {α : Type} (f : Bits B → α),
        RecordResult z.mem q (RouteWord.route (readRecord p f k t))) ∧
      Avoids P s (recordTicks p k) (rg q B) ∧
      TapeRAM.PrefixSafe P s (recordTicks p k) (recordCost q B p k P.length) recordWrites := by
  obtain ⟨z, ret, _, blind⟩ := record_placed (fun _ => ()) (W := recordWindow q B p k)
    lo le_rfl record_wide args tags live placed
  refine ⟨z, ret, ?_, blind, record_cost_eq ▸ ret.resources⟩
  intro α f
  obtain ⟨y, run, res, _⟩ := record_placed f (W := recordWindow q B p k) lo le_rfl
    record_wide args tags live placed
  exact (ret.unique run).symm ▸ res

/-- Chronological results under partial residency. Even the clock and
the peak belong to one return state independent of the choice of f. -/
theorem list_call {t : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (args : Args s.mem q d e B p k u)
    (tags : TaggedOn s.mem q t (listCells q B p k u)) (live : s.halted = false)
    (placed : At P s.pc (listProgram s.pc)) :
    ∃ z, Returned (listWindow q d e B p k u) P s z 47 (listTicks p k u)
        (listWrites d e u) (listCells q B p k u) ∧
      (∀ {α : Type} (f : Bits B → α),
        Decoded z.mem q d e (recordBits B p k) u (readList (readRecord p f k) u t)) ∧
      Avoids P s (listTicks p k u) (markCells q B p k u) ∧
      TapeRAM.PrefixSafe P s (listTicks p k u) (listCost q d e B p k u P.length)
        (listWrites d e u) := by
  obtain ⟨z, ret, _, blind⟩ := list_placed (fun _ => ()) lay list_room args tags live placed
  refine ⟨z, ret, ?_, blind, list_cost_eq ▸ ret.resources⟩
  intro α f
  obtain ⟨y, run, res, _⟩ := list_placed f lay list_room args tags live placed
  exact (ret.unique run).symm ▸ res

#print axioms record_prefix
#print axioms list_prefix
#print axioms record_call
#print axioms list_call

end CVPRelease.RouteTape
