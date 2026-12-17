import ExactCVP.ReleaseRiseLoopBoundary

/-! # Direct handoff from the placed producer -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured (At)
open CVPBase (gsLengthSq)
open CVPRelease.Flow (Exit)
open SpineLaw (Table rank)
open FlagImage (Stage)

variable {m n L unit : ℕ} {P body : Program} {x : Input m n} {s entry : State}

def joinedProgram (body : Program) (pc : ℕ) : Program :=
  SpineRAM.program pc ++ program body (pc+230)

theorem joined_length (body : Program) (pc : ℕ) :
    (joinedProgram body pc).length = 307 + body.length := by
  rw [joinedProgram,List.length_append,SpineRAM.program_length,program_length]
  omega

abbrev Descent (x : Input m n) (P : Program) (s entry : State) (L : ℕ) :=
  SpineRAM.Placed x.a x.d (gsLengthSq x.A) x.variance x.cache x.seed P s entry L

/-- The producer's own price witnesses suffice to bound the maximum raw
field used by the loop. -/
theorem fields_le (d : Descent x P s entry L) (hn : 0 < n) :
    x.fieldBits ≤ SpineRise.fieldBudget x.cache x.seed := by
  have h := SpineRise.descent_schedule hn d
  apply Finset.sup_le
  intro i _
  have b := h.fields i.val i.isLt
  exact max_le b.num b.den

theorem start_of_descent (d : Descent x P s entry L) (hn : 0 < n)
    (metadata : Metadata x s.mem) (tail : Guest.Clean x.firstFree s.mem) : Start x entry := by
  have high := d.layout.dest
  have first := d.proof.chain.context _ (List.getElem_mem x.length.1)
  rw [x.first] at first
  refine ⟨hn,high,first.positive,d.value,d.proof.output,metadata.keep ?_,?_,d.awake⟩
  · intro i p
    apply d.proof.path.frame
    rw [SpineRAM.mem_writes,SpineRAM.mem_bank,NextNorm.mem_writes]
    unfold Protected at p
    omega
  · intro i hi
    refine (d.proof.path.frame i ?_).trans (tail i hi)
    rw [SpineRAM.mem_writes]
    exact fun bad => bad.elim (fun low =>
      (not_lt_of_ge (high.trans ((Nat.le_add_right ..).trans hi)))
        (Nat.lt_succ_of_le (SpineRAM.bank_low low))) (fun bad => (not_lt_of_ge hi) bad.2)

/-- The middle machine is the actual live descent return. No register is
reset between these two images. -/
theorem joined (d : Descent x P s entry L) (hn : 0 < n)
    (metadata : Metadata x s.mem) (tail : Guest.Clean x.firstFree s.mem)
    (site : At P s.pc (joinedProgram body s.pc)) (single : Single x P body entry unit) :
    let k := SpineRAM.fuel (gsLengthSq x.A) x.variance x.cache x.seed
    let B := SpineRAM.timeBound n (WindowStep.inputBits x.cache x.seed)
      (SpineRAM.address x.a x.d n L) + cost x body unit entry.pc
    ∃ μ : PMF (Exit Table), Complete x P body entry unit μ ∧
      run P k s = PMF.pure entry ∧
      Stage P s B (x.dist 0) (Output x body entry unit) (μ.map (Exit.after k)) ∧
      (μ.map (Exit.after k)).map (fun e => readRows (rank x.A x.variance) e.state.mem) =
        RecPlan.build RecPlan.fair n (6 + Regime.logarithm n) x.A x.t x.variance ∧
      ∀ e ∈ μ.support, e.state.pc = s.pc + (joinedProgram body s.pc).length := by
  intro k B
  have h := start_of_descent d hn metadata tail
  unfold joinedProgram at site
  have loc := site.right
  rw [SpineRAM.program_length,← d.pc] at loc
  obtain ⟨μ,c⟩ := complete h loc single
  have hk := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks
    (H:=P) (k:=k) (s:=s) (by rw [d.span.run,PMF.mem_support_pure_iff]) d.awake).trans d.time)
  refine ⟨μ,c,d.span.run,⟨(c.path.segment.prepend d.span.run).weaken (Nat.add_le_add_right hk _),
    ?_,?_⟩,?_,?_⟩
  · rw [PMF.map_comp]; exact c.path.law
  · intro y hy
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨c.output e he,((c.path.post e he).2.trans
      (Nat.add_le_add_right d.time _)).trans_eq (Nat.add_assoc ..)⟩
  · rw [PMF.map_comp]; exact c.readback
  · intro e he
    rw [(c.output e he).location,program_length,d.pc,joined_length]; omega

#print axioms joinedProgram
#print axioms fields_le
#print axioms start_of_descent
#print axioms joined
end CVPRelease.RiseLoop
