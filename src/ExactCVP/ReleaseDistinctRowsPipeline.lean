import ExactCVP.ReleaseDistinctRowsStores

/-! # Observable handoff from chronological selection to row copying -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute
open Edge (ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

/-- The actual two intermediate states in the caller. At the second
one the count, IDs and payload pointers suffice to start a timed gather. -/
theorem pipeline {P : Prog} {s : CPU} {L : ℕ}
    (lay : Layout W B n d d) (input : Input B w X s.mem)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) (limit : s.pc+248 ≤ L) :
    ∃ (a b z : CPU) (i j : ℕ),
      Placed W L selectIDs P s a i (selectTicks n d w) (selectWrites B n) ∧
      Selection s.mem B w X a.mem ∧
      Placed W L (block aliasOps) P a b j 3 aliasWrites ∧
      execute P (i+j) s = PMF.pure b ∧ b.pc = s.pc+222 ∧
      GatherInput B.source B.ids B.dest X (chosen w X) b.mem ∧
      Chunks.Follows P b (gatherLog B.source B.ids B.dest X (chosen w X)) ∧
      (gatherLog B.source B.ids B.dest X (chosen w X)).flatMap stored =
        (TableRows.distinct (List.ofFn X)).flatMap List.ofFn ∧
      Placed W L distinctRows P s z (i+(j+gatherTicks (chosen w X).length d))
        (ticksFor n d w (chosen w X).length) (writes B n (chosen w X).length d) ∧
      Result s.mem B w X z.mem := by
  change AtPC P s.pc (codeAt ctl (lowered (.seq selectIDs (.seq (block aliasOps) gather))) s.pc)
    at code
  obtain ⟨va, i, st₁, hi, sel, fr, pre₁⟩ := selectIDs_run lay input fit hw
  obtain ⟨a, mem₁, pc₁, live₁, spans₁⟩ := st₁ s rfl
  have code₁ := code.first
  have lim₁ : s.pc+(lowered selectIDs).size ≤ L := by rw [selectIDs_size]; omega
  have span₁ := spans₁ P live code₁ L lim₁
  have first : Placed W L selectIDs P s a i (selectTicks n d w) (selectWrites B n) :=
    ⟨hi, span₁.run, pc₁, live₁ live, span₁, span₁.time,
      span₁.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _),
      mem₁.symm ▸ fr, pre₁, pre₁ P s rfl live code₁, (pre₁ P s rfl live code₁).frame⟩
  obtain ⟨vb, j, st₂, hj, ⟨base, stride⟩, reg, pre₂⟩ := alias_run lay input.args hw fr
  obtain ⟨b, mem₂, pc₂, live₂, spans₂⟩ := st₂ a mem₁
  have code₂ : AtPC P a.pc (codeAt ctl (lowered (.seq (block aliasOps) gather)) a.pc) :=
    pc₁.symm ▸ code.second
  have lim₂ : a.pc+(lowered (block aliasOps)).size ≤ L := by
    change a.pc+3 ≤ L
    rw [pc₁, selectIDs_size]
    omega
  have span₂ := spans₂ P first.live code₂.first L lim₂
  have writes₂ := pre₂ P a mem₁ first.live code₂.first
  have second : Placed W L (block aliasOps) P a b j 3 aliasWrites :=
    ⟨hj, span₂.run, pc₂, live₂ first.live, span₂, span₂.time,
      span₂.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _),
      by rw [mem₁, mem₂]; exact reg, by rw [mem₁]; exact pre₂, writes₂, writes₂.frame⟩
  have code₃ : AtPC P b.pc (codeAt ctl (lowered gather) b.pc) := pc₂.symm ▸ code₂.second
  have len := chosen_length w X
  have ready := selection_keep lay len sel (reg.mono Finset.subset_union_left)
  have dest := (reg 217 (by decide)).trans
    ((lay.select_reg fr 217 (by decide) (by decide)).trans input.args.dest)
  have table := lay.payload.select_table fr input.table
  have data : GatherInput B.source B.ids B.dest X (chosen w X) vb := by
    refine ⟨⟨base, stride, ready.output.args.dest, ready.output.count, dest⟩, ?_, ready.output.read⟩
    intro r c
    have high := lay.sort.pack.sourceHigh
    exact (reg _ (by simp only [aliasWrites, Finset.mem_insert, Finset.mem_singleton]
                     omega)).trans (table r c)
  have wide : Edge.FitsTable (W.env 0).width X := by
    have := (lay.packWidth hw).1
    unfold PackRows.wordWidth at this
    exact fun r c => (fit r c).trans (by omega)
  have gl := lay.gather lay.payload len
  have obs := gather_accesses gl data lay.sort.pack.count wide P b mem₂ second.live code₃
  obtain ⟨vz, last, resident, mat⟩ := gather_exact gl data lay.sort.pack.count wide
  have path₁ : ExactRun W selectIDs s.mem va i (selectWrites B n) := ⟨st₁, fr, pre₁⟩
  have path₂ : ExactRun W (block aliasOps) va vb j aliasWrites := ⟨st₂, reg, pre₂⟩
  have sub₁ : selectWrites B n ⊆ writes B n (chosen w X).length d := Finset.subset_union_left
  have sub₂ : aliasWrites ⊆ writes B n (chosen w X).length d :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have sub₃ : gatherWrites B.dest (chosen w X).length d ⊆ writes B n (chosen w X).length d :=
    Finset.subset_union_right.trans Finset.subset_union_right
  have path := (path₁.enlarge sub₁).seq ((path₂.enlarge sub₂).seq (last.enlarge sub₃))
  have order := chosen_order fit
  have output := selection_keep lay len sel (reg.union_trans last.frame)
  rw [order] at mat
  have result : Result s.mem B w X vz :=
    ⟨preserved lay len path.frame, output, resident, order, mat,
      output.output.indexes X (fun r c => (not_congr (PackRows.keys_eq_iff fit r c)).mp) order⟩
  obtain ⟨z, pc, running, post, span, cost, write, frame⟩ :=
    path.placed (post := Result s.mem B w X) result P s rfl live code L limit
  have bound : i+(j+gatherTicks (chosen w X).length d) ≤ ticksFor n d w (chosen w X).length :=
    Nat.add_le_add hi (Nat.add_le_add_right hj _)
  refine ⟨a, b, z, i, j, first, mem₁.symm ▸ sel, second, ?_, ?_, mem₂.symm ▸ data, obs,
    distinct_stores fit B, ⟨bound, span.run, pc, running, span, cost,
      cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),
      frame _ le_rfl z (by rw [span.run]; simp), path.writes, write, frame⟩, post⟩
  · rw [LinftySVP.Algorithm.run_add, span₁.run, PMF.pure_bind, span₂.run]
  · rw [pc₂, pc₁, selectIDs_size]
    rfl

#print axioms pipeline

end CVPRelease.DistinctRows
