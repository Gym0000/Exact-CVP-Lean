import ExactCVP.ReleaseLayerPriceFixture

/-! # Placed boundary tests for space, charge and the handoff -/

namespace CVPRelease.LayerPrice.Tests

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At)

/-- The host has an actual random instruction immediately after the exit. -/
theorem continuation : host[763]? = some (.randBit 139) := by
  have atTail := (At.self host).right.right 0 (by decide)
  simp only [Nat.zero_add, List.length_cons, List.length_nil,
    LayerTables.prefix_length, Nat.add_zero] at atTail
  exact atTail

/-- The statement includes the real clock and the preservation of a word
immediately below the incoming frontier. The old peak may be zero. -/
def Case (old : Memory) (k N frontier : ℕ) : Prop :=
  let s := start old k N
  let T := (N+1)*R (expanded 10)
  ∃ z j, run host j s = PMF.pure z ∧ j ≤ T ∧ z.time ≤ 73+T ∧
    z.pc = 763 ∧ z.halted = false ∧ host[z.pc]? = some (.randBit 139) ∧
    z.mem 113 = (frontier:ℤ) ∧ z.mem 146 = (frontier:ℤ) ∧ z.mem 150 = (N:ℤ) ∧
    z.mem 171 = -6 ∧ z.mem 172 = -4 ∧ Guest.Clean frontier z.mem ∧
    (∀ i ≤ j, ∀ u ∈ (run host i s).support, u.mem 269 = old 269 ∧ u.mem frontier = 0)

theorem check (old : Memory) {k N : ℕ} (hk : k ≤ 1) (hn : N ≤ 2) :
    Case old k N (270 + increment 1 1 k N) := by
  have pos : (0:ℚ) < 3/2 := by norm_num
  have eq : (seed.num:ℚ)/seed.den = 3/2 := by norm_num [seed]
  obtain ⟨z,j,e⟩ := layer.placed (P := host) (ctx hk N) (feed old hk hn)
    rfl (cache_at old k N) pos eq (controls hn) site
  obtain ⟨_,r⟩ := e.paid
  have pc : z.pc = 763 := e.pc
  have pay : j ≤ (rows k N).length.succ * R (expanded 10) := r.count.trans e.price
  have time : z.time ≤ 73 + ((rows k N).length+1)*R (expanded 10) := e.local_run.time
  let a := LayerTables.plan args seed 258 (rows k N).length 1 k (ctx hk N)
  have endEq : a.next = 270 + increment 1 1 k N :=
    e.ports.2.2.2.2.1.trans (congrArg (fun n => 270 + increment 1 1 k n) (count k N))
  rw [count] at pay time
  refine ⟨z,j,r.returned,pay,time,pc,r.live,by rw [pc]; exact continuation,
    e.ports.1.trans (congrArg Nat.cast endEq),e.ports.2.1.trans (congrArg Nat.cast endEq),
    e.handoff.fixed.1.trans (congrArg Nat.cast (count ..)),
    e.handoff.fixed.2.1 171 (by decide),e.handoff.fixed.2.1 172 (by decide),
    endEq ▸ e.handoff.clean,?_⟩
  intro i hi u hu
  have large : 270 ≤ 270 + increment 1 1 k N := Nat.le_add_right ..
  exact ⟨e.high_frame hi hu (by decide) (.inl (by decide)),
    (e.high_frame hi hu ((by decide : 256 < 270).trans_le large) (.inr endEq.le)).trans
      ((feed old hk hn).clean _ large)⟩

theorem zero_cut_empty (old : Memory) : Case old 0 0 270 :=
  check old (k := 0) (N := 0) (by decide) (by decide)

theorem full_cut_empty (old : Memory) : Case old 1 0 275 :=
  check old (k := 1) (N := 0) (by decide) (by decide)

theorem signed_children (old : Memory) : Case old 0 2 286 :=
  check old (k := 0) (N := 2) (by decide) (by decide)

theorem zero_stride (old : Memory) : Case old 1 2 288 :=
  check old (k := 1) (N := 2) (by decide) (by decide)

/-- At a nonzero index the multiplication retains the unreduced pair.
The power itself has 49 bits and the complete pair needs 59. -/
theorem power_pair :
    let x := {args with i := 2}
    let p := SpineRise.target seed x.n x.i
    x.levels = 48 ∧ x.j+1 = 48 ∧
      LinftySVP.Algorithm.bits (PickScan.power x.n x.i : ℤ) = 49 ∧
      p.num = 24 * 2^48 ∧ p.den = 16 ∧ LayerWeight.digits x seed = 59 := by
  intro x p
  have levels : x.levels = 48 := by rw [ForestArgs.Args.levels,x.ell_eq]; decide
  have power : PickScan.power x.n x.i = 2^48 := by
    rw [SpineRise.power_eq]
    exact congrArg (fun i : ℕ => 2^i) levels
  refine ⟨levels,by rw [ForestArgs.Args.j,levels],by rw [power_bits,levels],?_⟩
  simp only [p,LayerWeight.digits,SpineRise.target,power]
  decide

/-- A large address and a large child count are consumed only through
their widths in the address estimate. No corresponding list is evaluated. -/
theorem large_frontier (q : ℕ) :
    let x := {args with f := 270+2^q}
    let N := 2^q
    let h : LayerTables.Context x seed 258 N 1 1 :=
      ⟨le_rfl, (by decide : 265 ≤ 270).trans (Nat.le_add_right ..),
        by decide, (by decide : 258+CacheRAM.cells 1 ≤ 270).trans (Nat.le_add_right ..)⟩
    (LayerTables.plan x seed 258 N 1 1 h).next.size ≤ cursor (q+11) := by
  intro x N h
  have power : N.size ≤ q+1 := Nat.size_pow.le
  have ptr : x.f.size ≤ q+11 :=
    ScalarBounds.size_add ((by decide : (270:ℕ).size ≤ 10).trans (Nat.le_add_left 10 q))
      (power.trans (by omega))
  have one : 1 ≤ q+11 := by omega
  exact (cursor_le h ⟨one,one,one,Nat.zero_le _,one,Nat.zero_le _,one,one,ptr,Nat.zero_le _⟩
    (power.trans (by omega))).2

#print axioms continuation
#print axioms zero_cut_empty
#print axioms full_cut_empty
#print axioms signed_children
#print axioms zero_stride
#print axioms large_frontier
#print axioms power_pair
end CVPRelease.LayerPrice.Tests
