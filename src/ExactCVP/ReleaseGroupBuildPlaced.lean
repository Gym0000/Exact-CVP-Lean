import ExactCVP.ReleaseGroupBuildCost

/-! # Deterministic return and prefix frame at an arbitrary placement -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {P : Program} {t y : State} {k : ℕ}

/-- One actual step count witnesses return, machine time, operand bounds,
the universal write prefix, and preservation throughout this placement. -/
structure Execution (P : Program) (t y : State) (k w : ℕ) (x : Sources)
    (C : Twice.Cleared m n) (A : IntTable u n) (Y : IntTable v n)
    (h : Fin n → ℤ) (p : Pairs r u) : Prop
    extends LabelMaterial.Returned (window x u r v m n w) (t.pc+415) P t y 415 k
      (writes x r v m n (groups A p)) where
  bound : k ≤ ticks r v m n
  path : ExactRun (window x u r v m n w) buildText t.mem y.mem k
    (GroupBuild.writes x r v m n (groups A p))
  output : Result x C A Y h p t.mem y.mem
  inputs : ∀ j ≤ k, ∀ z ∈ (run P j t).support, Entry x C A Y h p z.mem ∧
    Preserved x r v m n (groups A p) t.mem z.mem
  price : y.time ≤ t.time + timeBound r v m n w (inputBits x u v (t.pc+415))

/-- The exact same return memory is available through Compose.Runs. -/
theorem Execution.runs (ex : Execution P t y k w x C A Y h p) :
    Runs (window x u r v m n w) buildText t.mem (ticks r v m n)
      (writes x r v m n (groups A p)) (fun z => z = y.mem ∧ Result x C A Y h p t.mem z) :=
  ⟨y.mem, k, ex.path.steps, ex.bound, ⟨rfl, ex.output⟩, ex.path.frame, ex.path.writes⟩

theorem Execution.prefixIn (ex : Execution P t y k w x C A Y h p) :
    PrefixIn buildText t.mem k (writes x r v m n (groups A p)) := ex.path.writes

theorem Execution.untouched (ex : Execution P t y k w x C A Y h p) :
    ∀ j ≤ k, ∀ z ∈ (run P j t).support, ∀ i, 256 < i →
      (i < x.d ∨ (plan x r v m n).next ≤ i) → z.mem i = t.mem i := by
  intro j hj z hz i hi sep
  have d := (ex.inputs j hj z hz).2
  exact sep.elim (d.parked i hi) (d.above (groups_le A p) i)

/-- A caller supplies a live state and an occurrence of the fixed program.
The data and code ceilings are derived locally. -/
theorem build_placed (b : Space x u r v m n) (e : Entry x C A Y h p t.mem)
    (a : Bounds w C A Y h) (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    ∃ y k, Execution P t y k w x C A Y h p := by
  obtain ⟨z, k, bound, path, out⟩ := build_path b (local_room ..) e a
  obtain ⟨y, pc, running, mem, span, time, wr, fr⟩ :=
    path.placed (post := fun i => i = z) rfl P t rfl live code (t.pc+415) (by rw [build_size])
  subst z
  rw [build_size] at pc
  refine ⟨y, k, ⟨span.run, pc, running, span.prefix, time, wr, fr⟩,
    bound, path, out, ?_, ?_⟩
  · intro j hj z hz
    have f := fr j hj z hz
    exact ⟨e.keep b (protect b _) f, preserved b f⟩
  · exact time.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ bound).trans (time_le b ..)) _)

#print axioms Execution.runs
#print axioms Execution.prefixIn
#print axioms Execution.untouched
#print axioms build_placed

end CVPRelease.GroupBuild
