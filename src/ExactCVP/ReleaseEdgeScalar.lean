import ExactCVP.ReleaseEdgeSteps

/-!
# Returning scalar edge computation

The loop derives its accumulator invariant from the two resident rows.
The descriptor, all high memory and any enclosing loop counters are framed.
-/

namespace CVPRelease.Edge

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {m : Memory} {p q d w : ℕ} {x y : Fin d → ℤ}

structure Scanning (p q : ℕ) (x y : Fin d → ℤ) (k : ℕ) (m : Memory) : Prop where
  input : EdgeInput p q x y m
  live : Live m k (suffix x y k)

/-- Public scalar return convention. Pointers are ready for reuse. -/
structure Scored (p q w : ℕ) (x y : Fin d → ℤ) (m : Memory) : Prop where
  input : EdgeInput p q x y m
  one : m 20 = 1
  done : m 21 = 0
  value : m 22 = Split.intEdge x y
  bound : bits (m 22) ≤ accWidth w d
  control : m ctl = 1

theorem Scanning.control {k : ℕ} (s : Scanning p q x y k m) (lay : RowLayout W p q d) :
    Scanning p q x y k (m.update ctl 1) := by
  have ctrl : ctl ∈ edgeWrites := mem_edgeWrites.mpr (.inr rfl)
  refine ⟨s.input.keep lay ((SameOutside.refl edgeWrites m).update ctrl 1), ?_⟩
  have eq : ctl = 256 := rfl
  constructor <;> simp [eq, Finsupp.update_apply, s.live.one, s.live.count, s.live.acc]

theorem Scanning.round {j : ℕ} (s : Scanning p q x y (j + 1) m)
    (lay : RowLayout W p q d) (hx : Fits w x) (hy : Fits w y)
    (width : accWidth w d ≤ (W.env 0).width) (hj : j < d) :
    ∃ u, ExactRun W edgeBody m u 9 edgeWrites ∧ Scanning p q x y j u := by
  let i : Fin d := ⟨j, hj⟩
  have wt : 2*w + 2 ≤ (W.env 0).width := (Nat.le_add_right ..).trans width
  have ww : w ≤ (W.env 0).width := by omega
  obtain ⟨u, load, live, a, b⟩ := load_exact i lay s.input s.live
    ((hx i).trans ww) ((hy i).trans ww)
  obtain ⟨v, add, next⟩ := add_exact lay.room live a b (hx i) (hy i)
    ((suffix_bits hx hy (j+1)).trans width) wt
  have path := load.seq add
  refine ⟨v, path, s.input.keep lay path.frame, ?_⟩
  rw [show j = i.val from rfl, suffix_step x y i]
  exact next

/-- Exact deterministic computation from the three specified registers.
There are no assumptions on any initial partial sum, scratch word or control. -/
theorem edge_exact (lay : RowLayout W p q d) (input : EdgeInput p q x y m)
    (hx : Fits w x) (hy : Fits w y) (width : accWidth w d ≤ (W.env 0).width) :
    ∃ u, ExactRun W edgeText m u (edgeTicks d) edgeWrites ∧ Scored p q w x y u := by
  obtain ⟨u, init, live⟩ := zero_exact lay input.dim
  have start : Scanning p q x y d u :=
    ⟨input.keep lay init.frame, by rw [suffix_start]; exact live⟩
  have ctrl : ctl ∈ edgeWrites := mem_edgeWrites.mpr (.inr rfl)
  have hd : d ≤ W.hi := (Nat.le_add_left ..).trans lay.pEnd
  obtain ⟨v, path, done, control⟩ := ExactRun.countdown (r := 21) (b := edgeBody)
    (I := Scanning p q x y) (ticks := 9) lay.room ctrl hd
    (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay)
    (fun _ _ hj inv => inv.round lay hx hy width hj) start
  have score := done.live.acc.trans (suffix_end x y)
  exact ⟨v, init.seq path, done.input, done.live.one, by simpa using done.live.count,
    score, score.symm ▸ score_bits hx hy, control⟩

/-- Composable scalar call. The whole write set consists of 20–24 and 256. -/
theorem edge_run (lay : RowLayout W p q d) (input : EdgeInput p q x y m)
    (hx : Fits w x) (hy : Fits w y) (width : accWidth w d ≤ (W.env 0).width) :
    Runs W edgeText m (edgeTicks d) edgeWrites (Scored p q w x y) := by
  obtain ⟨_, path, out⟩ := edge_exact lay input hx hy width
  exact path.runs out

/-- Placement in arbitrary caller code, including exact fall-through,
charged time, a deterministic run and the frame of every reachable prefix. -/
theorem edge_placed (lay : RowLayout W p q d) (input : EdgeInput p q x y m)
    (hx : Fits w x) (hy : Fits w y) (width : accWidth w d ≤ (W.env 0).width)
    (P : Program) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered edgeText) s.pc))
    (L : ℕ) (limit : s.pc + 17 ≤ L) :
    ∃ z : State, z.pc = s.pc + 17 ∧ z.halted = false ∧ Scored p q w x y z.mem ∧
      Span W L P s z (edgeTicks d) ∧ z.time ≤ s.time + W.unit L * edgeTicks d ∧
      WritePrefix P s (edgeTicks d) edgeWrites ∧
      ∀ k ≤ edgeTicks d, ∀ v ∈ (run P k s).support, SameOutside edgeWrites m v.mem := by
  obtain ⟨_, path, out⟩ := edge_exact lay input hx hy width
  exact path.placed (post := Scored p q w x y) out P s hm live code L limit

#print axioms edge_exact
#print axioms edge_run
#print axioms edge_placed

end CVPRelease.Edge
