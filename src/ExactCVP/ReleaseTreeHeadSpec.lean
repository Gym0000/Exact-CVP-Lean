import ExactCVP.ReleaseTreeHeadHandoff

/-! # Full support contracts at arbitrary placements -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open scoped ENNReal
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}
variable {w y : State} {j : ℕ} {out mid before ports ret : Maps (15*d) r → State}
    {lengths : Maps (15*d) r → ℕ}

/-- Even just the LeafBatch input in a uniform stage forces the chart
condition if the earlier physical row array is reused without writes. -/
theorem stage_necessary {b : ℕ} {ν : PMF (Flow.Exit (Maps (15*d) r))}
    (h : Entry a q s.mem) (room : a.rows + c*(2+2*(15*d+r)) ≤ a.p)
    (law : ν.map Flow.Exit.value = MatrixDraw.law d r)
    (post : ∀ x ∈ ν.support, Earlier a s.mem x.state.mem ∧
      (LeafPorts.job (keyed q x.value) (a.bases d r) a.k b).Input x.state.mem) :
    c = 0 ∨ d = 0 ∨ r = 0 := by
  apply ((readyRows_iff room h.valid.full (m := s.mem)).mp ?_).2
  refine ⟨room,fun M => ?_⟩
  have mem := MatrixDraw.law_mem M
  rw [← law] at mem
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  obtain ⟨earlier,ready⟩ := post x hx
  have back : Earlier a x.state.mem s.mem := fun i l u => (earlier i l u).symm
  exact back.words h.fit.rowsHigh room (keyed q x.value).base.leaf.problem.rows_length
    ready.leaf.arrays.rows

/-- The direct image, with the actual registers 105, 118 and 113 passed
unchanged to 163, 229 and 227. The charge covers every prefix of the
program. No argument restricts initial clocks, peak or stale data. -/
theorem spec (h : Entry a q s.mem) (rows : ReadyRows a q s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    ∃ t out mid ret, Execution a q P s t out mid ret ∧
      FlagImage.Stage P s (stepBound a q + polynomial a q s.pc)
        (CVP.Poisson.uniform (Maps (15*d) r)) (outcome a q P s)
        (TapeRAM.exits (MatrixDraw.law d r) ret (ticks a q)) ∧
      run P (ticks a q) s = (MatrixDraw.law d r).map ret ∧
      PrefixIn text s.mem (ticks a q) (writes (a.draw d r)) ∧
      TapeRAM.PrefixSafe P s (ticks a q) (polynomial a q s.pc) (writes (a.draw d r)) ∧
      ∀ M, outcome a q P s M (ret M) ∧
        Trace P s (ret M) (ticks a q) (15*d*r) (writes (a.draw d r)) ∧
        (run P (ticks a q) s).map (read d r) M = ((2 : ℝ≥0∞)^(15*d*r))⁻¹ := by
  obtain ⟨t,out,mid,ret,e⟩ := execute h rows live site
  refine ⟨t,out,mid,ret,e,⟨Flow.exact_run e.physical
    ((ticks_le h.valid).trans (Nat.le_add_right ..)),e.stage.law,?_⟩,
    e.physical,prefixIn h rows,resources e.physical (fun M => (e.post M).live)
      (fun M => (e.delivery M).time) e.written,fun M => ⟨e.delivery M,e.trace M,e.probability M⟩⟩
  intro x hx
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact ⟨e.delivery M,(e.delivery M).time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩

namespace Cached

/-- The general image. Uniform sampling precedes the paid chart
specialization. Every supported state already satisfies the producer ABI. -/
theorem spec (h : Entry a q s.mem) (data : Chart a q s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    ∃ t out mid before ports ret lengths, Execution a q P s t out mid before ports ret lengths ∧
      FlagImage.Stage P s (stepBound a q + polynomial a q s.pc)
        (CVP.Poisson.uniform (Maps (15*d) r)) (outcome a q P s) (exits a q ret lengths) ∧
      (∀ n ≥ stepBound a q, run P n s = (MatrixDraw.law d r).bind fun M =>
        run P (n-ticks a q (lengths M)) (ret M)) ∧
      ∀ M, outcome a q P s M (ret M) ∧
        Trace P s (ret M) (ticks a q (lengths M)) (15*d*r) (writes a d r c) ∧
        TapeRAM.PrefixSafe P (out M) (restTicks q (lengths M)) (polynomial a q s.pc)
          (restWrites a d r c) ∧
        (exits a q ret lengths).map (fun x => read d r x.state) M =
          ((2 : ℝ≥0∞)^(15*d*r))⁻¹ := by
  obtain ⟨t,out,mid,before,ports,ret,lengths,e⟩ := execute h data live site
  refine ⟨t,out,mid,before,ports,ret,lengths,e,
    ⟨e.segment.weaken (Nat.le_add_right ..),e.stage.law,?_⟩,fun _ hn => e.resume hn,
    fun M => ⟨e.delivery M,e.trace M,e.tailSafe M,e.probability M⟩⟩
  intro x hx
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact ⟨e.delivery M,(e.delivery M).time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩

end Cached

#print axioms stage_necessary
#print axioms spec
#print axioms Cached.spec
end CVPRelease.TreeHead
