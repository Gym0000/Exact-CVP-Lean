import ExactCVP.ReleaseScaledWeightsBuild

/-!
# Physical consumption of the generated table

This optional composition continues immediately at the adapter's return PC.
All tape positions belong to the supplied prepared tape. The reader can
take its fallback path without invalidating the shared table.
-/

namespace CVPRelease.ScaledWeights

open LinftySVP.Algorithm (Memory State Program run init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open WeightJoin (scoreBase ticks precision)
open EndLeaf (Request)

def cover (W V : Window) : Window :=
  ⟨258, max W.hi V.hi, max W.width V.width, by decide⟩

variable {W V : Window} {P : Program} {s z f : State} {E F : Finset ℕ}
    {j l b c price price' : ℕ}

/-- The two prices add on the same clock, including the boundary between
fragments. Widening the proof window leaves both prices in force. -/
theorem compose (build : PickRow.Charged W P buildText s z j b price E)
    (read : PickRow.Charged V P EndLeaf.text z f l c price' F)
    (code : At P s.pc (fragment ctl (lowered readText) s.pc)) :
    PickRow.Charged (cover W V) P readText s f (j+l) (b+c) (price+price') (E ∪ F) := by
  have pre := EndLeaf.widen_return (V := cover W V) (le_max_left ..) (le_max_left ..) build.toReturn
  have post := EndLeaf.widen_return (V := cover W V) (le_max_right ..) (le_max_right ..) read.toReturn
  have pay := (pre.seq post).charge read_clean (Nat.add_le_add build.count read.count) le_rfl code
  have cost : f.time ≤ s.time + (price+price') := by
    have := build.cost
    have := read.cost
    omega
  obtain ⟨_, _, tr, _⟩ := pay.trace
  exact ⟨pay.toReturn, code, pay.count, pay.returned, pay.stores, pay.bounds, pay.trace,
    pay.time, cost, (WeighAll.trace_peak tr).trans (by omega)⟩

variable {m d r k p mat dst : ℕ} {q : Request d r m k} {a : PickRow.Bases}
    {X : Data m (15*d+r)} {y : Column m} {D : ℤ} {tape : Scalar.Tape q.reader.count}

/-- A charged, relocatable execution all the way through the final shear.
The caller supplies neither a table of weights nor a cumulative array.
The returned handoff remains available to a subsequent reader. -/
theorem read_placed (rep : GramRebase.Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (high : 258 ≤ p) (entry : RequestInput p X y D q s.mem)
    (ptr : Matching p q a) (lay : EndLeaf.Layout (q.withTape tape) a mat dst)
    (sep : Apart q a mat (scoreBase p m (15*d+r-k) q.xs.length))
    (extra : Side q tape a mat dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered readText) s.pc)) :
    let N := q.xs.length
    let h := 15*d+r-k
    let b := precision N q.nOrig
    let o := scoreBase p m h N
    let c := q.withTape tape
    let H := EndLeaf.fieldWidth c
    let Y := EndLeaf.childWidth c
    let W := cover (buildWindow p X y D q a mat) (EndLeaf.window c a mat dst H Y)
    let cap := EndLeaf.cap c a mat dst (s.pc+270) H Y
    let costs := buildFee p X y D q a mat s.pc + cap.time
    let E := buildWrites o N ∪ EndLeaf.writes a dst (15*d+r) k
    ∃ (z u f : State) (j rev : ℕ),
      let count := j + EndLeaf.fuel c rev
      run P j s = PMF.pure z ∧ z.pc = s.pc+270 ∧ EndLeaf.Input c a mat dst z.mem ∧
      (∃ v w, EndLeaf.Execution P z u v w f c a mat dst H Y rev) ∧
      PickRow.Charged W P readText s f count (ticks m h N b+9+cap.ticks) costs E ∧
      run P count s = PMF.pure f ∧ f.pc = s.pc+794 ∧ f.halted = false ∧
      (∀ i ≤ EndLeaf.fuel c rev, ∀ x ∈ (run P (j+i) s).support, Handoff q a x.mem) ∧
      Handoff q a f.mem ∧ WordsAt f.mem dst (vw (q.reader.read q.M tape)) ∧
      ∀ more, run P (count+more) s = run P more f := by
  intro N h b o c H Y W cap costs E
  obtain ⟨z, j, build, ready⟩ := build_placed rep full hq high entry ptr lay sep extra live
    (P := P) code.first
  have next : At P z.pc (fragment ctl (lowered EndLeaf.text) z.pc) := build.pc ▸ code.second
  obtain ⟨u, v, w, f, rev, read, _⟩ := EndLeaf.from_input lay full hq hn ready build.live next
  have both := compose build read.paid code
  have pc : z.pc = s.pc + 270 := build.pc
  rw [pc] at both
  have keep (i : ℕ) (hi : i ≤ EndLeaf.fuel c rev) (x : State) (hx : x ∈ (run P i z).support) :
      Handoff q a x.mem := by
    have data := (read.preserved i hi x hx).1.shared
    exact ⟨data.sums, data.records⟩
  refine ⟨z, u, f, j, rev, build.returned, pc, ready, ⟨v, w, read⟩, both, both.returned,
    both.pc, both.live, ?_, keep _ le_rfl f (by rw [read.paid.returned, PMF.mem_support_pure_iff]),
    read.result.words, both.resume⟩
  intro i hi x hx
  rw [build.resume] at hx
  exact keep i hi x hx

/-- Library contract of the same complete deterministic fragment. -/
theorem read_runs {u : Memory} (rep : GramRebase.Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (high : 258 ≤ p) (entry : RequestInput p X y D q u)
    (ptr : Matching p q a) (lay : EndLeaf.Layout (q.withTape tape) a mat dst)
    (sep : Apart q a mat (scoreBase p m (15*d+r-k) q.xs.length))
    (extra : Side q tape a mat dst u) :
    let N := q.xs.length
    let h := 15*d+r-k
    let c := q.withTape tape
    let H := EndLeaf.fieldWidth c
    let Y := EndLeaf.childWidth c
    let W := cover (buildWindow p X y D q a mat) (EndLeaf.window c a mat dst H Y)
    let E := buildWrites (scoreBase p m h N) N ∪ EndLeaf.writes a dst (15*d+r) k
    Runs W readText u (ticks m h N (precision N q.nOrig) + 9 +
        EndLeaf.steps (15*d+r) c.leaf.p (ScalarBounds.bits N) H Y) E
      (fun f => Handoff q a f ∧ WordsAt f dst (vw (q.reader.read q.M tape))) := by
  intro N h c H Y W E
  obtain ⟨_, _, f, _, _, _, _, _, _, pay, _, _, _, _, kept, answer, _⟩ :=
    read_placed (s := init u) rep full hq hn high entry ptr lay sep extra rfl (At.self _)
  exact pay.toReturn.runs pay.count ⟨kept, answer⟩

#print axioms compose
#print axioms read_placed
#print axioms read_runs

end CVPRelease.ScaledWeights
