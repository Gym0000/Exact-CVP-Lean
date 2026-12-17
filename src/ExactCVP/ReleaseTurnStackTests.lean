import ExactCVP.ReleaseTurnStackBoundary

/-! # Empty frames, nonmonotone orders and a real sparse fork -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open scoped RSA.Machine.Primitives

namespace Boundary

variable {F : ℕ} {m : Memory} {s : State} {P : Program}

theorem empty (entry : Entry F m) :
    Runs (win (F+1) (bits (m 257))) (push []) m 8 (pushWrites F [])
      (fun a => a F = m 257 ∧ a 257 = (F : ℤ) ∧ Entry (F+1) a ∧
        ∀ b : Memory, Protected (F+1) a b → b 225 = ((F+1 : ℕ) : ℤ) →
        Runs (win (F+1) (max (bits (m 257)) (addressBits (F+1)))) (pop []) b 8 (popWrites [])
          (fun v => v 257 = m 257 ∧ v 212 = ((F+1 : ℕ) : ℤ) ∧
            v 217 = b 217 ∧ v 225 = b 225 ∧ ∀ j, 258 ≤ j → v j = b j)) := by
  have ok : Valid [] := legal_valid rfl
  have fit : width [] m ≤ bits (m 257) := by
    refine max_le le_rfl (Spill.width_le_iff.mpr ?_)
    exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  apply (push_runs (W := win (F+1) (bits (m 257))) ok entry le_rfl fit).1.result
  rintro a _ ⟨saved, space⟩
  refine ⟨saved.parent, saved.anchor, space, ?_⟩
  intro b g tail
  obtain ⟨_, c, out⟩ := pop_checked
    (W := win (F+1) (max (bits (m 257)) (addressBits (F+1)))) ok (saved.keep g)
    le_rfl (fit.trans (le_max_left ..)) (by rw [tail]; exact le_max_right ..)
  exact c.exactRun.runs ⟨out.parent, out.cursor.trans tail, out.outputs ok⟩

def reversed : List Reg := [r[255], r[0], r[115]]

theorem order (high : 265 ≤ F) (base : s.mem 212 = (F : ℤ)) (live : s.halted = false)
    (site : Guest.Placed P s.pc (image (pushOps reversed))) :
    ∃ a, Paid P (pushOps reversed) (F+4) (width reversed s.mem) (pushWrites F reversed) s a ∧
      a.mem F = s.mem 257 ∧ a.mem (F+1) = s.mem 255 ∧ a.mem (F+2) = s.mem 0 ∧
      a.mem (F+3) = s.mem 115 ∧ a.mem 212 = ((F+4 : ℕ) : ℤ) := by
  obtain ⟨a, pre, result⟩ := push_placed (rs := reversed) (legal_valid rfl) high base live site
  exact ⟨a, pre, result.parent, result.words 0 (by decide), result.words 1 (by decide),
    result.words 2 (by decide), result.cursor⟩

open OrientFork.Test (sample xs ys coin)

noncomputable def request : OrientFork.Request 1 1 := { sample xs ys with F := 265 }
noncomputable def args : Memory :=
  OrientFork.Test.load request ((OrientFork.Test.data (Finsupp.single 257 (-99))).update 212 265)

theorem sparse_input : Entry 265 args ∧ OrientFork.Raw request args ∧ args 257 = -99 := by
  have old := OrientFork.Test.input (Finsupp.single 257 (-99)) (.inl rfl : xs = xs ∨ xs = [])
    (.inl rfl : ys = ys ∨ ys = [])
  have same (j : ℕ) (lo : 258 ≤ j) :
      args j = OrientFork.Test.entry xs ys (Finsupp.single 257 (-99)) j := by
    rw [args, OrientFork.Test.entry, OrientFork.Test.outside _ _ _ (by omega),
      OrientFork.Test.outside _ _ _ (by omega)]
    simp [Finsupp.update_apply, show j ≠ 212 by omega]
  have lay : OrientFork.Layout request := by constructor <;> constructor <;> decide
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨old.pos, lay, OrientFork.Test.regs .., ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [args, OrientFork.Test.outside _ _ _ (by decide)]
    simp
  · intro j hj
    rw [same _ (by omega), OrientFork.Test.tail _ _ _ _ (by omega)]
    simp [show 257 ≠ j by omega]
  · exact fun i j => (same _ (lay.left.high.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans (old.left i j)
  · exact fun i j => (same _ (lay.right.high.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans (old.right i j)
  · exact fun i => (same _ (lay.shift.high.trans (Nat.le_add_right ..))).trans (old.shift i)
  · exact fun i j => (same _ (lay.matrix.high.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans (old.matrix i j)
  · exact fun i => (same _ (lay.target.high.trans (Nat.le_add_right ..))).trans (old.target i)
  · rw [args, OrientFork.Test.outside _ _ _ (by decide)]
    simp [OrientFork.Test.data, Finsupp.update_apply]

def sparseHost : Program := [.halt] ++ code (outerFork coin) 1 ++ [.halt]

/-- At the equality boundary the real fork skips the random dense body.
The old target descriptor at 131 is restored together with the negative anchor. -/
theorem sparse :
    let a := OrientFork.Test.start args
    ∃ B μ, Stage sparseHost a B (PMF.pure request.choice)
        (Done outer (adapt (OrientFork.program coin)) a 265) μ ∧
      μ.map (fun e => OrientFork.read 1 e.state.mem) = PMF.pure request.choice ∧
      ∀ e ∈ μ.support, e.state.pc = 585 ∧ e.state.mem 257 = -99 ∧ e.state.mem 131 = 261 ∧
        e.state.mem 212 = e.state.mem 225 ∧ Guest.Clean (e.state.mem 225).toNat e.state.mem := by
  intro a
  have site : At sparseHost a.pc (code (fork outer coin) a.pc) :=
    installed [.halt] [.halt] (outerFork coin)
  obtain ⟨entry, raw, old⟩ := sparse_input
  have small : request.Small := by decide
  obtain ⟨_, _, μ, path⟩ := fork_stage (cap := ⟨0, 0, 0⟩) (Z := []) (T := fun _ => 0)
    outer_valid entry raw (s := a) rfl site (fun excess => False.elim (not_lt_of_ge small excess))
  have stage := path.stage
  rw [OrientFork.Request.sparse_law small] at stage
  refine ⟨_, μ, stage, read_law stage, ?_⟩
  intro e he
  have g := (stage.post e he).1
  obtain ⟨G, _, again, cursor⟩ := g.result.again entry.high
  refine ⟨?_, g.result.anchor.trans old, (g.result.reg (i := 131) (by decide)).trans raw.regs.target,
    g.result.cursor, ?_⟩
  · rw [g.pc, finish]
    change a.pc + (lowered (fork outer coin)).size = _
    rw [fork_size, counts.2.2.1]
    rfl
  · rw [cursor, Int.toNat_natCast]
    exact again.clean

#print axioms reversed
#print axioms sparseHost
#print axioms empty
#print axioms order
#print axioms sparse_input
#print axioms sparse

end Boundary
end CVPRelease.TurnStack
