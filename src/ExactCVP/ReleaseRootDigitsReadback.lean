import ExactCVP.ReleaseRootDigitsProgram

/-!
# The raw table in memory

Registers 117 and 118 publish the count and base. Every word in the used
prefix is bounded, including duplicate occurrences. Nothing is asserted
about holes or the unused reservation. The map-law argument applies at any
placement and does not inspect the initial workspace.
-/

namespace CVPRelease.RootDigits

open CVP.Parameters
open Spec (Basis Coeff)
open LinftySVP.Algorithm (Memory State Program run bits)
open CVPRelease.Flow (Exit)
open ForestLoop (Batch Ready AtPC)
open FlagImage (Stage)

variable {m l n a R d r U W V Y : ℕ} {t : Fin m → ℚ} {Q : ℚ}
    {s : State} {P : Program}

/-- A word bound on every physical cell of the returned rectangle,
including the extra sign bit. At zero stride the rectangle is empty. -/
structure Resident (l U : ℕ) (mem : Memory) : Prop where
  rows : Rows U (AppendRoots.readback l mem)
  indexed : ∀ i : Fin (mem 117).toNat, ∀ j : Fin l,
    bits (mem ((mem 118).toNat + i.val*l + j.val)) + 1 ≤ U+1
  flat : ∀ k < (mem 117).toNat*l, bits (mem ((mem 118).toNat+k)) + 1 ≤ U+1

theorem resident {mem : Memory} (h : Rows U (AppendRoots.readback l mem)) :
    Resident l U mem := by
  have cells (i : Fin (mem 117).toNat) (j : Fin l) :
      bits (mem ((mem 118).toNat + i.val*l + j.val)) + 1 ≤ U+1 := by
    have hit : (fun j : Fin l => mem ((mem 118).toNat + i.val*l + j.val)) ∈
        AppendRoots.readback l mem := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact h.signed _ hit j
  refine ⟨h, cells, ?_⟩
  intro k hk
  let i : Fin ((mem 117).toNat*l) := ⟨k,hk⟩
  have bound := cells i.divNat i.modNat
  rw [Nat.add_assoc, Edge.flat_index] at bound
  exact bound

section Map

variable {α : Type} {μ : PMF (Exit α)} {e : Exit α}
    {A : Basis m (15*d+r)} {xs : Child A Q n}

/-- Transfer support to the actual in-memory list, even if other parts
of an exit differ for two outcomes with the same returned rows. -/
theorem readback_mem {law : PMF (List (Coeff l))}
    (eq : μ.map (fun y => AppendRoots.readback l y.state.mem) = law)
    (he : e ∈ μ.support) : AppendRoots.readback l e.state.mem ∈ law.support := by
  rw [← eq]
  exact (PMF.mem_support_map_iff ..).mpr ⟨e, he, rfl⟩

theorem readback (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hn : 0 < n) (hy : Rows Y xs)
    (eq : μ.map (fun y => AppendRoots.readback (15*d+r) y.state.mem) =
      Forest.forest A t Q RecPlan.fair n a R xs) (he : e ∈ μ.support) :
    let J := Forest.depth A Q n + 1
    let B := Y + increment m (15*d+r) n W V J
    (AppendRoots.readback (15*d+r) e.state.mem).length ≤ R * 2^(a+19*d+4*padding n) ∧
      Resident (15*d+r) B e.state.mem := by
  obtain ⟨len, rows⟩ := forest full ha ht pos hv hn hy (readback_mem eq he)
  exact ⟨len, resident rows⟩

theorem empty_readback (eq : μ.map (fun y => AppendRoots.readback (15*d+r) y.state.mem) =
      Forest.forest A t Q RecPlan.fair n a R []) (he : e ∈ μ.support) :
    Resident (15*d+r) 0 e.state.mem ∧ ∀ z ∈ AppendRoots.readback (15*d+r) e.state.mem, z = 0 :=
  let h := empty_child (readback_mem eq he)
  ⟨resident h.1, h.2⟩

end Map

section Switch

variable {x : ForestArgs.Args} {mode : Bool} {b : FreshForest.Ports}
    {A : Basis m (15*x.d+x.tail)} {xs : ForestSwitch.Children x A Q}

/-- Keep the original dispatcher's stage, exact price expression and
pushforward. Both dispatch arms and both installed link modes are covered.
The controller identifies the returned row at this very exit. -/
theorem execute (full : LinearIndependent ℚ A.col)
    (ha : ∀ u j, Spine.Fits W (A u j)) (ht : ∀ u, Spine.Fits W (t u))
    (pos : 0 < Q) (hv : Spine.Fits V Q) (hy : Rows Y xs)
    (valid : x.Valid) (idx : x.i = (Projector.step A Q x.n).index)
    (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (count : s.mem 150 = (xs.length:ℤ))
    (table : ∀ h : 0 < xs.length, FreshForest.Shared mode (Batch.fromArgs x) b
      (FreshForest.reader x A t Q xs h) s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (ForestSwitch.program mode s.pc)) :
    let u := Batch.fromArgs x
    let ans := Forest.forest A t Q RecPlan.fair x.n x.a x.reps xs
    let cost := ForestSwitch.price x A t Q xs mode b P.length s.pc
    let B := Y + increment m u.n x.n W V (Forest.depth A Q x.n+1)
    ∃ μ, Stage P s cost ans
        (AtPC u s.mem (ForestSwitch.step x A t Q xs) (ForestSwitch.exitPC mode s.pc) 0) μ ∧
      μ.map (fun e => AppendRoots.readback u.n e.state.mem) = ans ∧
      ∀ e ∈ μ.support,
        e.state ∈ (run P e.ticks s).support ∧ e.ticks ≤ cost ∧ e.state.time ≤ s.time + cost ∧
        AppendRoots.readback u.n e.state.mem = e.value ∧ e.value ∈ ans.support ∧
        Resident u.n B e.state.mem ∧ Rows B e.value ∧
        e.value.length ≤ x.reps * 2^(x.a+19*x.d+4*padding x.n) := by
  intro u ans cost B
  obtain ⟨μ, stage, law⟩ := ForestSwitch.execute valid idx xs hi input clean count table live site
  refine ⟨μ, stage, law, ?_⟩
  intro e he
  obtain ⟨len, words⟩ := readback full ha ht pos hv valid.1 hy law he
  have read : AppendRoots.readback u.n e.state.mem = e.value := (stage.post e he).1.2.control.read
  have mem := readback_mem law he
  have fit := words.rows
  rw [read] at mem
  change AppendRoots.readback (15*x.d+x.tail) e.state.mem = e.value at read
  rw [read] at fit len
  exact ⟨stage.segment.physical e he, stage.segment.bounded e he, (stage.post e he).2,
    read, mem, words, fit, len⟩

/-- Empty dispatch needs neither resident chart data nor a width or
independence assumption. Its actual roots have zero magnitude. -/
theorem vacant (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (Q : ℚ)
    (b : FreshForest.Ports) (valid : x.Valid) (idx : x.i = (Projector.step A Q x.n).index)
    (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (count : s.mem 150 = 0)
    (live : s.halted = false) (site : Guest.Placed P s.pc (ForestSwitch.program mode s.pc)) :
    let u := Batch.fromArgs x
    let ans := Forest.forest A t Q RecPlan.fair x.n x.a x.reps []
    let cost := ForestSwitch.price x A t Q [] mode b P.length s.pc
    ∃ μ, Stage P s cost ans
        (AtPC u s.mem (ForestSwitch.step x A t Q []) (ForestSwitch.exitPC mode s.pc) 0) μ ∧
      μ.map (fun e => AppendRoots.readback u.n e.state.mem) = ans ∧
      ∀ e ∈ μ.support, Resident u.n 0 e.state.mem ∧
        ∀ z ∈ AppendRoots.readback u.n e.state.mem, z = 0 := by
  obtain ⟨μ, stage, law⟩ := ForestSwitch.execute (b := b) (t := t) valid idx [] hi input clean
    count (fun h => (Nat.lt_irrefl 0 h).elim) live site
  exact ⟨μ, stage, law, fun _ he => empty_readback law he⟩

end Switch

#print axioms AppendRoots.readback
#print axioms ForestSwitch.program
#print axioms ForestSwitch.step
#print axioms Resident
#print axioms resident
#print axioms readback_mem
#print axioms readback
#print axioms empty_readback
#print axioms execute
#print axioms vacant

end CVPRelease.RootDigits
