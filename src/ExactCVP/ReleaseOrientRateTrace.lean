import ExactCVP.ReleaseOrientRateRun

/-! # The paid branches in the same placed execution -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost Fits)
open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open OrientFork (Request Packet Replies Raw Delivered Folded Searched low writes front sparse finish)
open OrientSwitch (Call exitPC densePC foldPC)
open OrientLink (program slot data width bound)
open CVPRelease.Flow (Exit)
open Spec (Coeff)

variable {m n K L l w : ℕ} {r : Request m n} {P Z : Program} {s z : State}
  {T : ℕ → ℕ} {μ : PMF (Exit (Coeff n))} {c : Schedule} {ρ δ : ℝ} {B A : Cost}

abbrev LinkedCall (r : Request m n) (P Z : Program) (T : ℕ → ℕ) (K : ℕ)
    (s z : State) (μ : PMF (Exit (Coeff n))) :=
  Call r (slot Z) r.inputBits (exitPC (slot Z) s.pc) (bound r P Z K (densePC s.pc)) Z T P s z μ

/-- Keep the physical handoff and packet witnesses when weakening the
budget. Neither the decision nor any dense choice is sampled again. -/
theorem traced (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (eq : r.c = c) (h : Inputs r (B n L) (JoinEnvelope.warmSize c n L))
    (host : P.length.size ≤ A n L) (cursor : r.F.size ≤ A n L) (entry : Entry r P Z s) :
    ∃ z μ, LinkedCall r P Z T K s z μ ∧ Execution r P Z T K s (fee c Z K B A n L) (G c B n L) μ := by
  obtain ⟨z,μ,path,owned⟩ := OrientLink.routed (r:=r) (by rw [eq]; exact fit) calls rate
    entry.raw entry.high entry.clean entry.live entry.placed
  have stage := path.uniform
  refine ⟨z,μ,path,price_le Z K eq ⟨h,entry.site.trans host,host,cursor⟩,h.space,
    ⟨stage.segment,stage.law,?_⟩,path.read_law⟩
  intro e he
  obtain ⟨out,time⟩ := stage.post e he
  obtain ⟨_,_,_,ge,room,row,clean⟩ := out.resident.endpoints
  have mem : e.value ∈ (Orient.law r.c r.B r.t r.w r.xs r.ys Z T).support := by
    rw [← stage.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨e,he,rfl⟩
  exact ⟨⟨out.pc.trans (exit_eq ..),out.live,path.wellFormed e he,out.kept,out.raw,owned e he,ge,
    OrientLink.cursor path e he,room,row,OrientWidth.law_bits (Nat.succ_pos _)
      (fun _ hx i => Nat.le_succ_of_le (r.fits.left _ hx i))
      (fun _ hy i => Nat.le_succ_of_le (r.fits.right _ hy i)) mem,clean⟩,time⟩

namespace Widths
variable (d : Widths r Z s.pc P.length l w) (path : LinkedCall r P Z T K s z μ)
include d path

theorem dispatch :
    run P (r.frontTicks+1) s = PMF.pure z ∧ r.frontTicks+1 ≤ scan w ∧
    z.time ≤ s.time + scan w ∧
    Runs (r.window r.inputBits) front s.mem r.frontTicks low (fun u => u = z.mem) ∧
    PrefixIn front s.mem r.frontTicks low ∧ SameOutside low s.mem z.mem :=
  ⟨path.route.paid.span.run,
    (path.route.paid.ticks (r.front_charge _ _)).trans d.test_le,
    path.route.charged.time.trans (Nat.add_le_add_left d.test_le _),
    path.route.trace.runs rfl,path.route.trace.writes,path.route.paid.frame⟩

theorem sparse_path (small : r.Small) :
    ∃ y, μ = PMF.pure ⟨r.choice,y,r.sparseTicks⟩ ∧ run P r.sparseTicks s = PMF.pure y ∧
      r.sparseTicks ≤ (r.cutoff+1)*scan w ∧ y.time ≤ s.time + (r.cutoff+1)*scan w ∧
      Runs (r.window r.inputBits) OrientFork.sparse z.mem (17+SparsePairs.searchTicks r.count m n)
        (writes r) (fun u => Searched r u ∧ SameOutside (writes r) z.mem u) ∧
      PrefixIn OrientFork.sparse z.mem (17+SparsePairs.searchTicks r.count m n) (writes r) ∧
      SameOutside (writes r) s.mem y.mem := by
  obtain ⟨y,ret,eq⟩ := path.sparse small
  have pay : r.sparseCost r.inputBits (exitPC (slot Z) s.pc) ≤ (r.cutoff+1)*scan w :=
    (r.sparse_cap small _ _).trans (Nat.mul_le_mul_left _
      ((OrientFork.uniform_poly le_rfl).trans d.scan_le))
  obtain ⟨_,_,arm,pre⟩ := ret.pieces path.route
  exact ⟨y,eq,ret.paid.span.run,(ret.paid.ticks (r.sparse_charge _ _)).trans pay,
    ret.charged.time.trans (Nat.add_le_add_left pay _),arm,pre,ret.paid.frame⟩

/-- A dense exit has an actual intermediate slot exit and a deterministic
two-reply fold. Prefix frames are stated on the fixed Text pieces. -/
theorem dense_path (big : r.cutoff < r.count) (u : Exit (Coeff n)) (hu : u ∈ μ.support) :
    ∃ (e : Exit (Replies n)) (p : Packet n),
      e.state.pc = foldPC (slot Z) s.pc ∧ e.state ∈ (run P e.ticks z).support ∧
      e.ticks ≤ pair r.c Z K n l w ∧ e.state.time ≤ z.time + pair r.c Z K n l w ∧
      p.values = e.value ∧ p.top ≤ OrderPair.cap (data r) (width r) ∧
      Delivered r (width r+2) p e.state.mem ∧
      run P (p.ticks m+2) e.state = PMF.pure u.state ∧
      p.ticks m+2 ≤ close w ∧ u.state.time ≤ e.state.time + close w ∧
      Runs (r.foldWindow (width r+2) p.top) finish e.state.mem (p.ticks m) low
        (fun v => Folded r p v ∧ SameOutside {256} v u.state.mem) ∧
      PrefixIn finish e.state.mem (p.ticks m) low ∧ SameOutside low e.state.mem u.state.mem ∧
      u.ticks = r.frontTicks+1+(e.ticks+(p.ticks m+2)) ∧ u.value = r.combine e.value := by
  have off := (path.dense big).1.flag
  obtain ⟨e,p,pc,ticks,time,actual,val,top,stored,ret,duration,clock,ans⟩ :=
    (path.dense_budget off).2 u hu
  obtain ⟨fold,pre,fr⟩ := ret.pieces
  exact ⟨e,p,pc,actual,ticks.trans (d.pair_le K),
    time.trans (Nat.add_le_add_left (d.pair_le K) _),val,top,stored,ret.paid.span.run,
    ret.paid.ticks (d.packet_le top),clock.trans (Nat.add_le_add_left d.fold_le _),
    fold,pre,fr,duration,ans⟩
end Widths

#print axioms traced
#print axioms Widths.dispatch
#print axioms Widths.sparse_path
#print axioms Widths.dense_path
end CVPRelease.OrientRate
