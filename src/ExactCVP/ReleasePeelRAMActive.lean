import ExactCVP.ReleasePeelRAMCost

/-! # Active hit and output cells

The unused suffix of each output buffer and the unused triple slots
belong to the caller's frame, even when quota far exceeds the input.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open LayerJoin (Buffers)
open RouteKeysRAM (Table)

/-- The prefix before the triples contains no output. After it, only
live triples, lane scratch, live row words and live paths may change. -/
def Active (p : Buffers) (n h q : ℕ) : Prop :=
  (p.hits ≤ q ∧ q < p.hits+3*h) ∨ (p.temp ≤ q ∧ q < p.newX) ∨
  (p.newX ≤ q ∧ q < p.newX+h*n) ∨ (p.newR ≤ q ∧ q < p.newR+h)

variable {a : Source} {q B j c t h : ℕ} {p : Buffers}

private theorem before (hi : 256 < q) (lo : (a.buffers c t).hits ≤ q) :
    q ∉ LayerInit.writes a ∧ q ∉ RouteKeysRAM.writes a.table ∧
    q ∉ Radix.sortWrites (a.buffers c t).ids a.u ∧
    q ∉ Slots.footprint (a.buffers c t).home a.u := by
  suffices small : q ∉ LayerInit.writes a ∧ q ∉ RouteKeysRAM.writes a.table ∧
      q ∉ Radix.sortWrites (a.buffers c t).ids a.u ∧
      q ∉ Slots.writes (a.buffers c t).home a.u from
    ⟨small.1,small.2.1,small.2.2.1,fun hit => small.2.2.2 (Slots.footprint_sub hit)⟩
  simp only [LayerInit.mem_writes,RouteKeysRAM.writes,RouteKeysRAM.targets,Finset.mem_union,
    RouteKeysRAM.mem_regs,Radix.sortWrites,Finset.mem_insert,Radix.mem_writes,
    Slots.mem_writes,Slots.mem_regs,mem_rg,Source.ids,Source.buffers,Table.n,Source.table,
    Source.n] at lo ⊢
  omega

private theorem after (hi : 256 < q) (hit : q ∈ LayerJoin.afterWrites a.table p h) :
    Active p a.n h q := by
  simp only [LayerJoin.afterWrites,LayerJoin.argRegs,EmitPairs.writes,EmitPairs.mem_regs,
    EmitPairs.mem_outputs,Finset.mem_union,mem_rg,Buffers.emit,Source.table,Table.n] at hit
  unfold Active Source.n
  omega

theorem body_active (hi : 256 < q) (lo : a.mid.hits ≤ q) (hit : q ∈ bodyWrites a) :
    Active a.mid a.n (nextSource a).u q := by
  obtain ⟨setup,keys,ids,home⟩ := before hi lo
  rcases Finset.mem_union.mp hit with call | move
  · rcases Finset.mem_union.mp call with init | join
    · exact (setup init).elim
    rcases Finset.mem_union.mp join with prod | emit
    · simp only [LayerJoin.beforeMiddle,Middle.sortWrites,Middle.buildWrites,Finset.mem_union] at prod
      rcases prod with key | sort | index | pass
      · exact (keys key).elim
      · exact (ids sort).elim
      · exact (home index).elim
      change q ∈ Middle.writes (a.mid.scan a.table) a.u (nextSource a).u at pass
      rw [Middle.mem_writes,Middle.mem_regs] at pass
      change (q = 256 ∨ (20 ≤ q ∧ q < 33)) ∨ (a.mid.temp ≤ q ∧ q < a.mid.newX) ∨
        (a.mid.hits ≤ q ∧ q < a.mid.hits+3*(nextSource a).u) at pass
      unfold Active
      omega
    · exact after hi emit
  · rw [mem_advance] at move
    omega

theorem finish_active (hi : 256 < q) (lo : (a.top B).hits ≤ q) (hit : q ∈ finishWrites a B) :
    Active (a.top B) a.n (LayerInit.count a B) q := by
  obtain ⟨setup,keys,ids,home⟩ := before hi lo
  rcases Finset.mem_union.mp hit with copy | call
  · rw [Finset.mem_singleton] at copy
    omega
  rcases Finset.mem_union.mp call with init | join
  · exact (setup init).elim
  rcases Finset.mem_union.mp join with save | scan
  · rw [Finset.mem_singleton] at save
    omega
  rcases Finset.mem_union.mp scan with prod | emit
  · simp only [LayerJoin.beforeRoot,RootPass.sortWrites,RootPass.buildWrites,Finset.mem_union] at prod
    rcases prod with key | sort | index | pass
    · exact (keys key).elim
    · exact (ids sort).elim
    · exact (home index).elim
    change q ∈ RootPass.writes ((a.top B).scan a.table) a.u (LayerInit.count a B) at pass
    rw [RootPass.mem_writes,RootPass.mem_regs] at pass
    change ((q = 256 ∨ (20 ≤ q ∧ q < 34) ∨ (200 ≤ q ∧ q < 206)) ∨
      ((a.top B).temp ≤ q ∧ q < (a.top B).newX)) ∨
      ((a.top B).hits ≤ q ∧ q < (a.top B).hits+3*LayerInit.count a B) at pass
    unfold Active
    omega
  · exact after hi emit

theorem hits_ge (a : Source) (c t : ℕ) : a.p ≤ (a.buffers c t).hits := by
  simp only [Source.buffers,Source.table]
  omega

theorem root_active (hi : 256 < q) (lo : ((bottom a).top B).hits ≤ q)
    (hit : q ∈ writes a B) : Active ((bottom a).top B) a.n (answer a B).length q := by
  rcases Finset.mem_union.mp hit with early | late
  · have lt : q < (bottom a).p := (loop_high hi early).2
    exact (lt.not_ge ((hits_ge ..).trans lo)).elim
  · rw [← bottom_dim a,(answer_bottom a B).2]
    exact finish_active hi lo late

/-- Locate a position in any intermediate allocation. Earlier layers
end below it, and later layers start beyond its last cell. -/
theorem loop_active {i : ℕ} (index : i < j) (hi : 256 < q)
    (lo : (descend a i).mid.hits ≤ q) (last : q < (nextSource (descend a i)).p)
    (hit : q ∈ loopWrites a j) :
    Active (descend a i).mid (descend a i).n (nextSource (descend a i)).u q := by
  induction j generalizing a i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero =>
      rcases Finset.mem_union.mp hit with early | late
      · exact body_active hi lo early
      · exact (last.not_ge (loop_high hi late).1).elim
    | succ i =>
      rcases Finset.mem_union.mp hit with early | late
      · have lower : (nextSource a).p ≤ q :=
          (descend_ptr (nextSource a) i).trans ((hits_ge ..).trans lo)
        exact ((body_high hi early).2.not_ge lower).elim
      · exact ih (a := nextSource a) (i := i) (Nat.lt_of_succ_lt_succ index) lo last late

theorem descend_mono {i j : ℕ} (le : i ≤ j) : (descend a i).p ≤ (descend a j).p := by
  induction i generalizing a j with
  | zero => exact descend_ptr a j
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih (a := nextSource a) (Nat.le_of_succ_le_succ le)

theorem next_descend (a : Source) (i : ℕ) : descend a (i+1) = nextSource (descend a i) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => exact ih (nextSource a)

theorem middle_active {i : ℕ} (index : i < a.j) (hi : 256 < q)
    (lo : (descend a i).mid.hits ≤ q) (last : q < (nextSource (descend a i)).p)
    (hit : q ∈ writes a B) :
    Active (descend a i).mid (descend a i).n (nextSource (descend a i)).u q := by
  rcases Finset.mem_union.mp hit with early | late
  · exact loop_active index hi lo last early
  · rw [← next_descend] at last
    exact (last.not_ge ((descend_mono index).trans (finish_high hi late).1)).elim

variable {W : Window} {P : Image} {s z v : CPU} {k : ℕ}

theorem SplitRun.inactive (r : SplitRun W P a B s z k) (hj : j ≤ k)
    (hv : v ∈ (execute P j s).support) (hi : 256 < q) (lo : ((bottom a).top B).hits ≤ q)
    (off : ¬Active ((bottom a).top B) a.n (answer a B).length q) : v.mem q = s.mem q :=
  r.saved j hj v hv q (fun hit => off (root_active hi lo hit))

theorem SplitRun.inactive_middle (r : SplitRun W P a B s z k) (hj : j ≤ k)
    (hv : v ∈ (execute P j s).support) {i : ℕ} (index : i < a.j) (hi : 256 < q)
    (lo : (descend a i).mid.hits ≤ q) (last : q < (nextSource (descend a i)).p)
    (off : ¬Active (descend a i).mid (descend a i).n (nextSource (descend a i)).u q) :
    v.mem q = s.mem q :=
  r.saved j hj v hv q (fun hit => off (middle_active index hi lo last hit))

#print axioms root_active
#print axioms middle_active
#print axioms SplitRun.inactive
#print axioms SplitRun.inactive_middle

end CVPRelease.PeelRAM
