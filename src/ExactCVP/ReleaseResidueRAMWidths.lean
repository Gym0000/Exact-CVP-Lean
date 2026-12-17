import ExactCVP.ReleaseResidueRAMOrder
import ExactCVP.ReleaseResidueRAMCost

/-! Width of every newly written value, including indirect I/O.
Old scratch cells need no bound before their first write. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open LinftySVP.WordRAM.Compiler
open GaussRAM (Aligned relocate PriceTrace)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {P : LinftySVP.Algorithm.Program} {s z v : LinftySVP.Algorithm.State}

variable {q : ℕ → LinftySVP.Algorithm.State} {ops : ℕ → LinftySVP.Algorithm.Instr}

theorem tag_bits {a : ℕ} {v : ℤ} (h : (a,v) ∈ reads src p x) :
    LinftySVP.Algorithm.bits v ≤ 2 := by
  suffices ∀ (ls : List Bool) (s : ℕ), (a,v) ∈ PickTicket.tagReads s ls →
      LinftySVP.Algorithm.bits v ≤ 2 from this _ _ h
  intro ls
  induction ls with
  | nil => intro _ h; cases h
  | cons b rest ih =>
    intro s h
    rw [PickTicket.tagReads, List.mem_cons] at h
    rcases h with eq | mem
    · have e : v = Pilot.B.tag b := congrArg Prod.snd eq
      rw [e]
      cases b <;> decide
    · exact ih _ mem

private theorem written_bound {d cells pc a : ℕ} {op : LinftySVP.Algorithm.Instr}
    (ok : allowed op = true) (bound : InstructionBounds cells d m op)
    (loaded : ∀ r t, op = .load r t → LinftySVP.Algorithm.bits (m (m t).toNat) ≤ d)
    (stored : ∀ r t, op = .store r t → LinftySVP.Algorithm.bits (m t) ≤ d)
    (hit : writeTarget m op = some a) :
    LinftySVP.Algorithm.bits ((op.exec pc m).2 a) ≤ 2*d+1 := by
  have upd (r : ℕ) (v : ℤ) (eq : some r = some a)
      (hv : LinftySVP.Algorithm.bits v ≤ 2*d+1) :
      LinftySVP.Algorithm.bits ((m.update r v) a) ≤ 2*d+1 := by
    obtain rfl := Option.some.inj eq
    simpa using hv
  cases op with
  | const r t => exact upd r t hit (bound.2.trans (by omega))
  | add r l b =>
    exact upd r _ hit
      ((LinftySVP.Algorithm.bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l b =>
    exact upd r _ hit
      ((LinftySVP.Algorithm.bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l b => exact upd r _ hit ((LinftySVP.Algorithm.bits_mul_bound _ _).trans
      ((Nat.add_le_add bound.2.2.2.1 bound.2.2.2.2).trans (by omega)))
  | emod r l b => exact upd r _ hit ((LinftySVP.Algorithm.bits_emod_bound _ _).trans
      ((Nat.add_le_add bound.2.2.2.1 bound.2.2.2.2).trans (by omega)))
  | ediv r l b =>
    have div : LinftySVP.Algorithm.bits (m l / m b) ≤ LinftySVP.Algorithm.bits (m l) :=
      Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)
    exact upd r _ hit ((div.trans bound.2.2.2.1).trans (by omega))
  | load r t => exact upd r _ hit ((loaded r t rfl).trans (by omega))
  | store r t => exact upd (m r).toNat _ hit ((stored r t rfl).trans (by omega))
  | jmpPos => cases hit
  | _ => cases ok

namespace Execution

variable (f : Execution w P s z p src dst x)
    (tr : Trace P s z (ticks p x) w.hi (dataWidth w) q ops)
include f tr

theorem written (hj : j < ticks p x) {a : ℕ}
    (hit : writeTarget (q j).mem (ops j) = some a) :
    LinftySVP.Algorithm.bits ((q (j+1)).mem a) ≤ 2*dataWidth w + 1 := by
  obtain ⟨live, ok, bound⟩ := tr.paid j hj
  rw [tr.next j hj]
  apply written_bound (pc := (q j).pc) ok bound _ _ hit
  · intro r t eq
    have h := (f.toPlaced.trace.loaded_iff ((q j).mem t).toNat
      ((q j).mem ((q j).mem t).toNat)).mp
      ⟨j, hj, q j, tr.toPriceTrace.support hj.le, live, r, t, by rw [tr.fetch j hj, eq], rfl, rfl⟩
    exact (tag_bits h).trans (by unfold dataWidth; omega)
  · intro r t eq
    obtain ⟨rfl, rfl, i, rfl⟩ := ((f.stores tr).exactTimes j hj r t).mp eq
    rw [((f.stores tr).values i).2, Setup.bits_nat, padded_val]
    exact (Nat.size_le_size (Nat.mod_lt _ f.pos).le).trans
      ((f.bounds.base f.small).trans (by unfold dataWidth; omega))

end Execution

#print axioms Execution.written

end CVPRelease.ResidueRAM
