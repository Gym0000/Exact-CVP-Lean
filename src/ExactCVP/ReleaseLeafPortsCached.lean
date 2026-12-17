import ExactCVP.ReleaseLeafPortsCache
import ExactCVP.ReleaseLeafPortsTrace

/-! # A placed variance computation followed by preparation and production -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

open CVPRelease.Flow (Exit Segment)
open LeafBatch (Row area Route)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

variable {v : VarianceRAM.Bases}

def cacheFee (q : Request d r D c) (v : VarianceRAM.Bases) (pc : ℕ) :=
  let A := VarianceRAM.addressBudget (VarianceRAM.baseBits v (pc+2)) c
  let H := (fields q).fieldBits
  let B := 4*H + 6*q.nOrig^3 + c + 91 + 3*q.nOrig.size
  (1 + 3*A + (B+A+3)^2) * (20 + c*(104*H+97))

theorem cache_price (q : Request d r D c) (v : VarianceRAM.Bases) (pc : ℕ) :
    (cacheWindow q v).unit (pc+112) * cacheTicks q ≤ cacheFee q v pc := by
  have addr := VarianceRAM.address_le (le_refl c) v (pc+2) (fields q).fieldBits q.base.leaf.p
  have hi : addressBits (max (cacheWindow q v).hi (pc+112)) ≤
      VarianceRAM.addressBudget (VarianceRAM.baseBits v (pc+2)) c := addr
  have wid : (cacheWindow q v).width =
      4*(fields q).fieldBits + 6*q.nOrig^3 + c + 91 + 3*q.nOrig.size :=
    congrArg (· + 3*q.nOrig.size) (VarianceRAM.width_eq c (fields q).fieldBits q.base.leaf.p)
  rw [MatVec.price_eq,wid,cacheTicks,VarianceRAM.ticks_eq]
  unfold cacheFee
  exact Nat.mul_le_mul (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) (by omega)

theorem cache_placed (full : LinearIndependent ℚ q.A.col) (b : Layout q a)
    (apart : Apart q a) (sep : VarianceRAM.Separate v c) (h : CacheInput q a k v s.mem)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered cacheText) s.pc)) :
    ∃ y j, PickRow.Charged (cacheWindow q v) P cacheText s y j (cacheTicks q)
      (cacheFee q v s.pc) (cacheWrites a.qs c) ∧ Input q a k y.mem := by
  obtain ⟨u,j,steps,bound,entry,fr,wr⟩ := cache_runs full b apart sep h
  obtain ⟨y,mem,ret⟩ := PickRow.returning live steps fr wr
  exact ⟨y,j,ret.charge cache_clean bound (cache_price q v s.pc) code,mem.symm ▸ entry⟩

/-- An optional upstream connection. Both the tape stride and its product
with the cut are built on the machine. Only the stride passes through to
the new text, which recomputes the product. -/
theorem cache_producer (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q)
    (hn : 0 < q.nOrig) (b : Layout q a) (apart : Apart q a) (sep : VarianceRAM.Separate v c)
    (h : CacheInput q a k v s.mem) (live : s.halted = false) (code : At P s.pc (cacheImage s.pc)) :
    ∃ y j z, ∃ μ : PMF (Exit (List (Row (15*d+r)))),
      PickRow.Charged (cacheWindow q v) P cacheText s y j (cacheTicks q)
        (cacheFee q v s.pc) (cacheWrites a.qs c) ∧
      y.pc = s.pc+112 ∧ y.mem 254 = (stride q : ℤ) ∧ Execution q a k P y z ∧
      z.pc = s.pc+147 ∧ (job q a k y.pc).Input z.mem ∧
      Segment P s (j + fuel q a k y.pc) μ ∧
      μ.map (fun x => LeafBatch.read (15*d+r) x.state.mem) = LeafBatch.joint q k ∧
      ∀ x ∈ μ.support, x.state.pc = s.pc+712 ∧ x.state.halted = false ∧
        WordsAt x.state.mem (dest q a) (x.value.flatMap vw) ∧
        x.ticks ≤ cacheTicks q + fuel q a k y.pc ∧
        x.state.time ≤ s.time + (cacheFee q v s.pc + time q a k y.pc) ∧
        Route P s.pc (s.pc+712) (cacheWrites a.qs c ∪ area (job q a k y.pc) 0 k)
          s x.state x.ticks := by
  obtain ⟨y,j,pre,entry⟩ := cache_placed full b apart sep h live code.first
  have py : y.pc = s.pc+112 := pre.pc
  have rest : At P y.pc (combinedImage y.pc) := by rw [py]; exact code.second
  obtain ⟨z,_,e,_,seg,_,law,out⟩ := producer full hq hn b entry pre.live rest
  have pz : z.pc = s.pc+147 := by rw [e.call.exit_pc,py]
  refine ⟨y,j,z,_,pre,py,entry.regs.stride,e,pz,e.ready,seg.prepend pre.returned,?_,?_⟩
  · rw [PMF.map_comp]
    exact law
  intro x hx
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  have res := out w hw
  refine ⟨res.pc.trans (by rw [py]),res.live,res.data,Nat.add_le_add pre.count res.steps,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact res.clock.trans (Nat.add_le_add_right pre.cost _)
  · exact ((Route.charged pre).mono le_rfl (by omega) Finset.subset_union_left).seq
      (res.route.mono (by omega) (by omega) Finset.subset_union_right)

#print axioms cache_price
#print axioms cache_placed
#print axioms cache_producer

end CVPRelease.LeafPorts
