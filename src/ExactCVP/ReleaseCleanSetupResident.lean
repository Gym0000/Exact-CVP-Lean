import ExactCVP.ReleaseCleanSetupConsumer

/-! # Resident inputs and the physical CorrBatch handoff -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)

open Edge (tableView rowView)
open ParityKeys (rowsAt rowsAt_length)
variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

theorem Args.input (a : Args D u m n v) :
    Input D (tableView v D.matrix m n) (rowView v D.target m) (rowsAt v D.source u n) v := by
  refine ⟨?_, fun _ _ => rfl, fun _ => rfl, ParityKeys.rowsAt_table v D.source u n⟩
  rwa [rowsAt_length]

/-- No list, height, allocation, count of winners or code limit is supplied. -/
theorem from_memory (h : High D u m n) (a : Args D u m n s.mem)
    (scale : Scaled A t D.e (tableView s.mem D.matrix m n) (rowView s.mem D.target m))
    (qpos : 0 < D.q) (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    let X := tableView s.mem D.matrix m n
    let V := rowView s.mem D.target m
    let xs := rowsAt s.mem D.source u n
    ∃ z k, Placed (s.pc+381) D A t X V xs P s z k ∧
      Output D u (answer D A t xs) z.mem ∧ k ≤ (u+1)*rate u m n ∧
      z.time ≤ s.time + timeBound D u m n (dataWidth D u m n s.mem) (s.pc+381) := by
  have hi : High D (rowsAt s.mem D.source u n).length m n := by rwa [rowsAt_length]
  obtain ⟨z, k, p⟩ := placed hi a.input scale qpos live code le_rfl
  exact ⟨z, k, p, by simpa only [rowsAt_length] using p.out,
    by simpa only [rowsAt_length] using p.phase.path.bound.trans (ticks_le ..),
    by simpa only [rowsAt_length] using p.charge⟩

theorem batch_rows (h : CorrBatch.Rows v D.source xs) : Edge.TableAt v D.source xs.get :=
  fun i => h i.val (xs.get i) (List.getElem?_eq_getElem i.isLt)

/-- Only these ten register values and the two scoring arrays are needed
besides the batch return. Neither 102 nor 107 needs another assignment. -/
structure Scoring (D : Descriptor) (X : IntTable m n) (V : Fin m → ℤ) (v : Mem) : Prop where
  rows : v 120 = (m : ℤ)
  cols : v 121 = (n : ℤ)
  matrix : v 122 = (D.matrix : ℤ)
  target : v 123 = (D.target : ℤ)
  a : v 130 = (D.a : ℤ)
  d : v 131 = (D.d : ℤ)
  e : v 132 = D.e
  b : v 133 = D.b
  q : v 134 = D.q
  free : v 135 = (D.free : ℤ)
  xs : Edge.TableAt v D.matrix X
  vs : Edge.RowAt v D.target V

theorem Scoring.input (g : Scoring D X V v) (src : v 102 = (D.source : ℤ))
    (count : v 107 = (xs.length : ℤ)) (rows : CorrBatch.Rows v D.source xs) : Input D X V xs v :=
  ⟨⟨g.rows, g.cols, g.matrix, g.target, src, count, g.a, g.d, g.e, g.b, g.q, g.free⟩,
    g.xs, g.vs, batch_rows rows⟩

variable {c : CorrBatch.Params m n} {p j : ℕ} {start : CPU} {raw : List (Coeff n)} {r : ℚ}

/-- Charge the two adjacent returns in the very same host program. The
batch may use different integer representations internally. Its rational
basis and target determine the clearing equations at this boundary. -/
theorem after_batch (batch : CorrBatch.Execution c P p D.source raw start s j)
    (fuel : c.cap = CleanList.cap c.B D.d r)
    (h : High D (survivors D c.B c.t r c.us raw).length m n)
    (g : Scoring D X V s.mem) (scale : Scaled c.B c.t D.e X V) (qpos : 0 < D.q)
    (code : AtPC P s.pc (program s.pc)) :
    let xs := survivors D c.B c.t r c.us raw
    let ys := CleanList.program c.B c.t r (margin D) D.d D.a c.us raw
    ∃ z k, Placed (s.pc+381) D c.B c.t X V xs P s z k ∧
      execute P (j+k) start = PMF.pure z ∧ z.pc = start.pc + 554 ∧ z.halted = false ∧
      Output D xs.length ys z.mem ∧
      TrimRAM.readRows n z.mem = Lists.finish c.B c.t r (margin D) D.d D.a c.us raw ∧
      z.time ≤ start.time + c.time +
        timeBound D xs.length m n (dataWidth D xs.length m n s.mem) (s.pc+381) := by
  have src := batch.preserved.1.output
  have dense := batch.dense
  dsimp only at dense
  rw [fuel] at dense
  have input := g.input src dense.1 dense.2.2
  obtain ⟨z, k, call, out, eq, time⟩ := consumer (us := c.us) (raw := raw) (r := r)
    rfl h input scale qpos batch.live code
  have pc : z.pc = s.pc + 381 := call.phase.path.pc
  exact ⟨z, k, call, by rw [LinftySVP.Algorithm.run_add, batch.law, PMF.pure_bind]; exact call.phase.path.path,
    by rw [pc, batch.pc, Nat.add_assoc], call.phase.path.live, out, eq,
    time.trans (Nat.add_le_add_right batch.time _)⟩

#print axioms from_memory
#print axioms batch_rows
#print axioms Scoring.input
#print axioms after_batch

end CVPRelease.CleanSetup
