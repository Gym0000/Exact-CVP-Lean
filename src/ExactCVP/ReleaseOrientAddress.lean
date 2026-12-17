import ExactCVP.ReleaseOrientLink

/-! # The winning row is clear of the next guest header -/
namespace CVPRelease.OrientLink
open LinftySVP.Algorithm (Program State Memory)
open LinftySVP.Layered.Main (Window)
open OrientFork (Request Raw Packet Replies)
open OrientSwitch (Call High)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Fits)
open FlagImage (Stage)
open Spec (Coeff)

variable {m n : ℕ} {P Z : Program} {s z v : State} {T : ℕ → ℕ} {ρ δ : ℝ}
    {r : Request m n} {K w F f p : ℕ}

theorem held {W : Window} {a b u : Memory} {x : Option (Coeff n)} {y : ScoreFold.Reply n}
    (c : OrderFrame.Completed p f w a b x) (e : OrderFrame.PairAt F b u)
    {k : ℕ} (slot : ScoreFold.Slot W k u F y) :
    ∀ r, y = some r → 265 ≤ r.1 := by
  intro old eq
  subst y
  have on : b 183 = 1 := e.tag.symm.trans slot.tag
  have ptr : b 184 = (old.1:ℤ) := e.ptr.symm.trans (slot.payload old rfl).1
  cases x with
  | none =>
    have off : b 183 = 0 := c.row.1
    omega
  | some x =>
    have := (c.payload rfl).1
    rwa [ptr,Int.toNat_natCast] at this

theorem selected (p : Packet n) (r : Request m n) (top : 265 ≤ p.top)
    (first : ∀ x, p.first = some x → 265 ≤ x.1)
    (second : ∀ x, p.second = some x → 265 ≤ x.1) : 265 ≤ p.pointer r := by
  rw [OrientFork.Packet.pointer,OrientFork.Packet.selected]
  cases h : p.first with
  | none =>
    cases g : p.second with
    | none => exact top
    | some y => exact second y g
  | some x =>
    cases g : p.second with
    | none => exact first x h
    | some y =>
      rw [ScoreFold.advance]
      split
      · exact second y g
      · exact first x h

theorem above {x : Replies n} (pair : OrderPair.Output (data r) P Z w z x v)
    (packet : Packet n) {b : ℕ} (stored : OrientFork.Delivered r b packet v.mem) :
    265 ≤ packet.pointer r := by
  obtain ⟨_,_,a,u,c,d,f,g,i,j,path,_,receipt⟩ := pair
  have loc := Int.natCast_inj.mp (stored.desc.symm.trans receipt.addr)
  have left := receipt.left
  have right := receipt.right
  rw [← loc] at left right
  exact selected packet r (receipt.high.trans stored.space)
    (held path.storage.first left stored.stream.head)
    (held path.storage.second right stored.stream.tail.head)

theorem routed (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false) (put : Guest.Placed P s.pc (program s.pc Z)) :
    ∃ z μ, Call r (slot Z) r.inputBits (OrientSwitch.exitPC (slot Z) s.pc)
      (bound r P Z K (OrientSwitch.densePC s.pc)) Z T P s z μ ∧
      ∀ e ∈ μ.support, 265 ≤ (e.state.mem 217).toNat := by
  obtain ⟨z,route⟩ := OrientSwitch.route (body:=slot Z) a r.inputBits live put le_rfl
  by_cases small : r.Small
  · obtain ⟨μ,call⟩ := OrientSwitch.conditional (cap:=bound r P Z K (OrientSwitch.densePC s.pc))
      (Z:=Z) (T:=T) a hi clean route (fun _ => r.fits)
      (fun entry => (not_lt.mpr small entry.large).elim)
    refine ⟨z,μ,call,?_⟩
    intro e he
    obtain ⟨y,out,eq⟩ := call.sparse small
    rw [eq,PMF.mem_support_pure_iff] at he
    subst e
    change 265 ≤ (y.mem 217).toNat
    rw [out.result.ptrs.answer,Int.toNat_natCast]
    have h := hi.free a
    simp only [Request.bases];omega
  have large := lt_of_not_ge small
  have entry := route.entry hi clean large
  have input := from_test entry
  obtain ⟨ν,run,_⟩ := OrderPair.execute (d:=data r) fit calls rate input (signed r)
    entry.live entry.placed
  have pay := SearchFork.weaken run (billed input P Z K)
  have slotRun : OrientSwitch.DenseStage r (slot Z)
      (bound r P Z K (OrientSwitch.densePC s.pc)) Z T P s z ν := by
    rw [← entry.site]
    exact ⟨pay.segment,pay.law,fun y hy => ⟨deliver entry (pay.post y hy).1 K,(pay.post y hy).2⟩⟩
  obtain ⟨g,steps,stage⟩ := OrientSwitch.dense_call a hi route large slotRun
  refine ⟨z,_,⟨route,?_,fun h => (small h).elim,fun _ => ⟨entry,ν,slotRun,g,steps,rfl⟩⟩,?_⟩
  · rw [Request.cost,ite_eq_right small];exact stage
  intro e he
  obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  obtain ⟨packet,_,_,stored,ret,_⟩ := (steps y hy).packet
  change 265 ≤ ((g y).state.mem 217).toNat
  rw [ret.out.ptr,Int.toNat_natCast]
  exact above (run.post y hy).1 packet stored

#print axioms held
#print axioms above
#print axioms routed
end CVPRelease.OrientLink
