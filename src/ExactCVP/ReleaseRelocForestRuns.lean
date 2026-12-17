import ExactCVP.ReleaseRelocForestBody

/-!
# Using relocated instructions in the real host

The price window ends at the physical successor of a text. In particular,
these results make no comparison with the cost of running at address zero.
-/

namespace CVPRelease.RelocForest

open LinftySVP.Algorithm (Program State Memory run instructionCost)
open LinftySVP.Algorithm.Structured (At fragment fragment_length fragment_seq SameOutside
  testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open GaussRAM (relocate)
open ForestLoop (Kernel)
open Guest (Placed)

variable {P earlier : Program} {base pc k cap : ℕ} {s z : State}
  {W : Window} {t : Text} {E : Finset ℕ} {post : Memory → Prop}

/-- A path of supported steps, with the exact time charged by the fetched
instructions. The random choices are those of the host run. -/
def Bill (P : Program) (s z : State) (k budget : ℕ) : Prop :=
  ∃ q op, MatrixDraw.Path P s k q op ∧ q k = z ∧
    z.time = s.time + ∑ i ∈ Finset.range k, instructionCost (q i).mem (op i) ∧
    (∑ i ∈ Finset.range k, instructionCost (q i).mem (op i)) ≤ budget

theorem bill_of_support (path : z ∈ (run P k s).support) (live : z.halted = false)
    (bound : z.time ≤ s.time + cap) : Bill P s z k cap := by
  obtain ⟨xs, charges, len, total⟩ := RouteKeysRAM.paid_of_support path live
  obtain ⟨q, op, tr, last, sum⟩ := MatrixDraw.path_of_charges charges
  rw [len] at tr last sum
  exact ⟨q, op, tr, last, by rw [sum, total], by rw [sum]; omega⟩

/-- Eliminate an actual library certificate at the shifted placement.
The returned witness includes the span, the prefix of writes, and its
frame at every supported intermediate state, even for an empty text. -/
theorem installed_runs (cert : Runs W t s.mem cap E post) (live : s.halted = false)
    (entry : s.pc = base + pc)
    (site : Placed P (base + pc) ((fragment ctl (lowered t) pc).map (relocate base))) :
    ∃ z k, DistinctRows.Placed W (s.pc + (lowered t).size) t P s z k cap E ∧
      post z.mem ∧ PrefixIn t s.mem k E ∧ SameOutside E s.mem z.mem ∧
      Bill P s z k (W.unit (s.pc + (lowered t).size) * cap) := by
  have here : At P s.pc (fragment ctl (lowered t) s.pc) := by
    rw [entry, GaussRAM.fragment_shift]
    exact site
  obtain ⟨z, n, path, out⟩ := DistinctRows.place_run cert live here le_rfl
  have mem : z ∈ (run P n s).support := by rw [path.path]; simp
  exact ⟨z, n, path, out, path.prefixIn, path.frame, bill_of_support mem path.live path.charge⟩

/-- Link an arbitrary deterministic text to a relocatable continuation.
The latter is available at the machine's returned PC on the same host. -/
theorem chain_runs {cm : Kernel} (hc : Relocatable cm)
    (cert : Runs W t s.mem cap E post) (live : s.halted = false)
    (site : Placed P s.pc
      ((chain (fragment ctl (lowered t)) cm 0).map (relocate s.pc))) :
    ∃ z k, DistinctRows.Placed W (s.pc + (lowered t).size) t P s z k cap E ∧
      post z.mem ∧ Bill P s z k (W.unit (s.pc + (lowered t).size) * cap) ∧
      Placed P z.pc (cm z.pc) := by
  obtain ⟨first, next⟩ := chain_sites (text_relocatable t) hc site
  rw [fragment_length] at next
  rw [(text_relocatable t).origin s.pc] at first
  obtain ⟨u, j, path, out, _, _, paid⟩ :=
    installed_runs (base := s.pc) (pc := 0) cert live rfl first
  exact ⟨u, j, path, out, paid, by rw [path.pc]; exact next⟩

/-- Specialization to a caller-provided projected text. Only the size of
its lowering is needed to recover the absolute assembly. -/
theorem text_body_map (size : (lowered t).size = 1082) (base : ℕ) :
    (origin (fragment ctl (lowered t) 0)).map (relocate base) =
      fragment ctl (lowered t) base ++ (AuxChart.program (base + 1082) ++
        (AuxPublish.program (base + 1305) ++ AuxWalk.program (base + 1353))) := by
  rw [map_body ((fragment_length ..).trans size), ← (text_relocatable t).origin base]

/-- A supplied run of the earlier text hands off to the actual chart.
No semantic property of the earlier text is built into the linker. -/
theorem projected_handoff (size : (lowered t).size = 1082)
    (cert : Runs W t s.mem cap E post) (live : s.halted = false)
    (site : Placed P s.pc ((origin (fragment ctl (lowered t) 0)).map (relocate s.pc))) :
    ∃ z k, DistinctRows.Placed W (s.pc + 1082) t P s z k cap E ∧
      post z.mem ∧ Bill P s z k (W.unit (s.pc + 1082) * cap) ∧
      z.pc = s.pc + 1082 ∧ Placed P z.pc (AuxChart.program z.pc) := by
  have loc := body_sites ((fragment_length ..).trans size) site
  obtain ⟨u, j, path, out, _, _, paid⟩ :=
    installed_runs (base := s.pc) (pc := 0) cert live rfl loc.entry
  have next := path.pc
  rw [size] at next path paid
  exact ⟨u, j, path, out, paid, next, by rw [next]; exact loc.chart⟩

/-- The constant spill lists around a compiled body are literally the
compilation of the existing library's surrounding text. -/
theorem wrapped_text (rs : List Spill.Reg) (src dst : Spill.Reg) (t : Text) (pc : ℕ) :
    wrapped rs src dst (fragment ctl (lowered t)) pc =
      fragment ctl (lowered (Spill.surround src dst rs t)) pc := by
  change _ = fragment ctl (.seq (lowered (Spill.text .save src rs))
    (.seq (lowered t) (lowered (Spill.text .restore dst rs)))) pc
  rw [wrapped, chain, chain, fragment_seq, fragment_seq, Spill.fixed, Spill.fixed,
    Spill.text_size]
  unfold Spill.saveCode Spill.restoreCode
  rw [Spill.image_length]

/-- Saving and restoring around a stochastic kernel uses the same host
and each branch's own duration. The saved interval need only agree at
the two endpoints of the middle computation. -/
theorem wrapped_run {cm : Kernel} {rs : List Spill.Reg} {src dst : Spill.Reg} {p : ℕ}
    (hc : Relocatable cm) (save : Spill.Valid src rs) (restore : Spill.Valid dst rs)
    (high : 258 ≤ p) (ptr : s.mem src.val = (p : ℤ)) (live : s.halted = false)
    (site : Placed P s.pc ((wrapped rs src dst cm 0).map (relocate s.pc))) :
    let w := Spill.width .save p rs s.mem
    ∃ a, Spill.Return P .save src p rs w s a ∧ Placed P a.pc (cm a.pc) ∧
      ∀ n b, b ∈ (run P n a).support → b.halted = false →
        b.pc = a.pc + (cm a.pc).length → Spill.Kept p rs.length a.mem b.mem →
        b.mem dst.val = (p : ℤ) →
        ∃ z, Spill.Sandwich P src dst p rs w n s a b z ∧
          z.pc = s.pc + (wrapped rs src dst cm s.pc).length ∧
          (∀ r ∈ rs, z.mem r.val = s.mem r.val) ∧
          z.time = s.time + Spill.bill .save src rs s.mem +
            (b.time - a.time) + Spill.bill .restore dst rs b.mem := by
  intro w
  obtain ⟨first, middle, last, finish⟩ := wrapped_sites rs src dst hc site
  obtain ⟨a, saved⟩ := Spill.save_placed save high ptr live first
  refine ⟨a, saved, by rw [saved.next]; exact middle, ?_⟩
  intro n b path running endp kept reload
  rw [hc.length a.pc, saved.next] at endp
  have here : Placed P b.pc (Spill.restoreCode rs dst) := by rw [endp]; exact last
  obtain ⟨u, both⟩ := saved.around restore path kept reload running here
  exact ⟨u, both, by rw [both.restore.next, endp, finish], fun _ hr => both.recovered hr,
    both.clock⟩

/-- The installed dispatch charges for the absolute jump address on both
the taken and fall-through paths. No heap invariant is needed for the test. -/
theorem Sites.dispatch (h : Sites P base earlier) {n : ℕ}
    (entry : s.pc = base + 1353) (live : s.halted = false) (count : s.mem 150 = (n : ℤ)) :
    let u := testState 150 (base + 2636) s
    Clear.Path P s u 1 (SmallDispatch.branchFee (base + 2636) n.size) ∅ ∧
    u.mem = s.mem ∧ u.pc = (if 0 < n then base + 2636 else base + 1354) ∧
    Placed P u.pc (ForestArgs.image u.pc) ∧
    P[u.pc + 87]? = some (.jmpPos 119 (u.pc + 89)) := by
  intro u
  have sw := h.switch
  have fetch : P[s.pc]? = some (.jmpPos 150 (base + 2636)) := by rw [entry]; exact sw.dispatch
  have branch : u.pc = (if 0 < n then base + 2636 else base + 1354) := by
    simp only [u, testState_pc, count, Int.natCast_pos, entry]
  refine ⟨Clear.Path.jump live fetch count, rfl, branch, ?_⟩
  rw [branch]
  split
  · exact ⟨sw.freshInit, sw.freshTest⟩
  · exact ⟨sw.vacantInit, sw.vacantTest⟩

/-- The actual 87-instruction text runs after the test and reaches the
selected loop guard. Its writes and price come from the library certificate. -/
theorem Sites.setup (h : Sites P base earlier) {n : ℕ} {x : ForestArgs.Args}
    (entry : s.pc = base + 1353) (live : s.halted = false) (count : s.mem 150 = (n : ℤ))
    (valid : x.Valid) (input : ForestArgs.Input x s.mem) :
    let u := testState 150 (base + 2636) s
    let cost := SmallDispatch.branchFee (base + 2636) n.size + ForestArgs.timeBudget x u.pc
    ∃ v, ForestArgs.Returned P u x v ∧
      run P (1 + ForestArgs.ticks x) s = PMF.pure v ∧
      Bill P s v (1 + ForestArgs.ticks x) cost ∧
      SameOutside ForestArgs.writes s.mem v.mem ∧
      PrefixIn ForestArgs.text u.mem (ForestArgs.ticks x) ForestArgs.writes ∧
      v.pc = (if 0 < n then base + 2723 else base + 1441) ∧
      P[v.pc]? = some (.jmpPos 119 (v.pc + 2)) := by
  intro u cost
  obtain ⟨jump, mem, pcEq, init, test⟩ := h.dispatch entry live count
  obtain ⟨v, path⟩ := ForestArgs.placed init jump.live valid (by rw [mem]; exact input)
  have law : run P (1 + ForestArgs.ticks x) s = PMF.pure v := by
    rw [LinftySVP.Algorithm.run_add, jump.run_eq, PMF.pure_bind, path.law]
  have time : v.time ≤ s.time + cost :=
    (path.time.trans_eq (congrArg (· + ForestArgs.timeBudget x u.pc) jump.time)).trans_eq
      (Nat.add_assoc ..)
  refine ⟨v, path, law, bill_of_support (by rw [law]; simp) path.live time,
    path.frame, path.pre, ?_, ?_⟩
  · rw [path.pc, pcEq]
    split <;> rfl
  · rw [path.pc]
    exact test

#print axioms Bill
#print axioms bill_of_support
#print axioms installed_runs
#print axioms chain_runs
#print axioms text_body_map
#print axioms projected_handoff
#print axioms wrapped_text
#print axioms wrapped_run
#print axioms Sites.dispatch
#print axioms Sites.setup

end CVPRelease.RelocForest
