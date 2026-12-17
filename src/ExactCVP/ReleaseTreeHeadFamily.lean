import ExactCVP.ReleaseTreeHeadSpec

/-! # Direct image for a compatible family of logical readers

The witnesses of validity may vary with the key. All physical arrays
and registers belong to one entry memory. The common duration and
price follow from those words, including the final inclusive sum.
-/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

variable {q' : Request d r D c} {F : Maps (15*d) r → Request d r D c}
    {out mid ret : Maps (15*d) r → State}

structure Compatible (a : Args) (F : Maps (15*d) r → Request d r D c) (m : Memory) : Prop where
  entry : ∀ M, Entry a (F M) m
  room : a.rows + c*(2+2*(15*d+r)) ≤ a.p
  rows : ∀ M, WordsAt m a.rows (keyed (F M) M).base.leaf.problem.rows

theorem Entry.total (h : Entry a q m) :
    m (a.sums + (q.xs.length-1)) = (LeafPorts.mass q : ℤ) := by
  change _ = (Weights.Pure.total (Suffix.lookup q.base.leaf.tab) : ℤ)
  rw [Weights.Pure.total_eq,← Lookup.total_eq (Suffix.lookup q.base.leaf.tab) q.pos]
  exact (CenterRAM.coord_fields.mp h.sums) ⟨q.xs.length-1,Nat.sub_lt q.pos Nat.one_pos⟩

/-- All parameters controlling the number of steps, costs and physical
tape length are determined by one set of resident cells. -/
theorem Entry.agree (h : Entry a q m) (g : Entry a q' m) :
    q.xs.length = q'.xs.length ∧ q.nOrig = q'.nOrig ∧
      LeafPorts.stride q = LeafPorts.stride q' ∧ LeafPorts.mass q = LeafPorts.mass q' := by
  have N := Int.ofNat_inj.mp (h.regs.children.symm.trans g.regs.children)
  have last := h.total
  rw [N] at last
  exact ⟨N,Int.ofNat_inj.mp (h.regs.orig.symm.trans g.regs.orig),
    Int.ofNat_inj.mp (h.regs.stride.symm.trans g.regs.stride),
    Int.ofNat_inj.mp (last.symm.trans g.total)⟩

theorem Entry.price_eq (h : Entry a q m) (g : Entry a q' m) (pc : ℕ) :
    wireWidth a q = wireWidth a q' ∧
    LeafPorts.budget q (a.bases d r) a.k pc = LeafPorts.budget q' (a.bases d r) a.k pc ∧
    ticks a q = ticks a q' ∧ q.reader.count = q'.reader.count := by
  obtain ⟨N,n,w,T⟩ := h.agree g
  simp only [wireWidth,LeafPorts.budget,ticks,LeafPorts.count_eq,N,n,w,T,and_self]

theorem Wired.reindex (e : Wired a q P s t out mid) (h : Entry a q' s.mem) :
    Wired a q' P s t out mid := by
  refine ⟨⟨h,e.copy,e.loaded,e.draw⟩,?_,e.loadedWire⟩
  rw [← (e.entry.price_eq h 0).1]
  exact e.second

namespace Family

def ref (F : Maps (15*d) r → Request d r D c) := F (zeroMap d r)

structure Execution (a : Args) (F : Maps (15*d) r → Request d r D c) (P : Program)
    (s t : State) (out mid ret : Maps (15*d) r → State) : Prop
    extends Wired a (ref F) P s t out mid where
  compatible : Compatible a F s.mem
  ports : ∀ M, LeafPorts.Execution (keyed (F M) M) (a.bases d r) a.k P (mid M) (ret M)

theorem execute (h : Compatible a F s.mem) (live : s.halted = false)
    (site : At P s.pc (image s.pc)) :
    ∃ t out mid ret, Execution a F P s t out mid ret := by
  obtain ⟨f,g,l,n⟩ := placement site
  obtain ⟨t,out,st⟩ := start (h.entry (zeroMap d r)) live f g
  obtain ⟨mid,wd⟩ := st.connect l
  have each (M : Maps (15*d) r) :
      ∃ z, LeafPorts.Execution (keyed (F M) M) (a.bases d r) a.k P (mid M) z := by
    have data := h.entry M
    have b := data.fit
    obtain ⟨K,regs⟩ := ((wd.reindex data).result M)
    have ready := data.arrays (free := (a.draw d r).next) K.earlier
      (K.earlier.words b.rowsHigh h.room (keyed (F M) M).base.leaf.problem.rows_length
        (h.rows M)) K.resident
    exact LeafPorts.placed data.valid.positive (b.layout M b.rowsHigh
      (h.room.trans (Cached.grow a d r)) le_rfl) ⟨regs,ready⟩ (wd.second M).live
      (by rw [wd.pcWire]; exact n)
  choose ret ports using each
  exact ⟨t,out,mid,ret,wd,h,ports⟩

namespace Execution
variable (e : Execution a F P s t out mid ret)
include e

theorem steps_eq (M : Maps (15*d) r) :
    LeafPorts.ticks (LeafPorts.mass (keyed (F M) M)) =
      LeafPorts.ticks (LeafPorts.mass (ref F)) :=
  congrArg LeafPorts.ticks ((e.compatible.entry M).agree e.entry).2.2.2

theorem physical : run P (ticks a (ref F)) s = (MatrixDraw.law d r).map ret := by
  rw [ticks,run_add,show run P 8 s = PMF.pure t from e.copy.run_eq,PMF.pure_bind,e.draw.resume]
  apply congrArg (PMF.bind (MatrixDraw.law d r))
  funext M
  rw [show 14 = wire.length+1 from rfl,(e.second M).resume,← e.steps_eq M]
  exact (e.ports M).call.paid.returned

theorem written : WritePrefix P s (ticks a (ref F)) (writes (a.draw d r)) := by
  refine writePrefix_append e.copy.run_eq (writePrefix_mono e.copy.prefix_writes
    Finset.subset_union_left) (writePrefix_mono ?_ Finset.subset_union_right)
  refine Pilot.B.drawWritePrefix_map e.draw.physical
    (writePrefix_mono e.draw.written Finset.subset_union_left) (fun M => ?_)
  rw [← e.steps_eq M]
  exact writePrefix_mono (writePrefix_append (e.second M).run_eq
    (writePrefix_mono (e.second M).prefix_writes Finset.subset_union_left)
    (writePrefix_mono (e.ports M).call.paid.stores Finset.subset_union_right))
    Finset.subset_union_right

theorem time (M : Maps (15*d) r) : (ret M).time ≤ s.time + polynomial a (ref F) s.pc := by
  have cost := (e.ports M).call.paid.cost
  rw [e.pcWire] at cost
  have same := ((e.compatible.entry M).price_eq e.entry (s.pc+130)).2.1
  have paid : (ret M).time ≤ (mid M).time +
      LeafPorts.fee (LeafPorts.budget (F M) (a.bases d r) a.k (s.pc+130)) := cost
  rw [same] at paid
  exact ((paid.trans (Nat.add_le_add_right (e.timeWire M) _)).trans_eq
    (Nat.add_assoc ..)).trans (Nat.add_le_add_left (polynomial_bound ..) _)

theorem delivery (M : Maps (15*d) r) :
    Delivery a (F M) (a.bases d r) (s.pc+130) (polynomial a (ref F) s.pc)
      (writes (a.draw d r)) P s M (ret M) := by
  have path : ret M ∈ (run P (ticks a (ref F)) s).support := by
    rw [e.physical]
    exact (PMF.mem_support_map_iff ..).mpr ⟨M,MatrixDraw.law_mem M,rfl⟩
  have h := e.compatible.entry M
  have f := (e.ports M).call.paid.frame
  have K := ((e.reindex h).result M).1.keep h.fit.high
    (fun i lo hi => f i (by rw [LeafPorts.mem_writes]; omega))
    (fun i hi _ => f i (LeafPorts.high_out hi))
  exact deliver K h.valid (e.pcWire M) (e.ports M) (e.written.frame _ le_rfl _ path)
    (e.time M) path

theorem trace (M : Maps (15*d) r) :
    Trace P s (ret M) (ticks a (ref F)) (15*d*r) (writes (a.draw d r)) := by
  have tr := (copy_trace e.copy rfl).join ((e.toStart.trace M).join
    ((copy_trace (e.second M) rfl).join (ports_trace (e.ports M))))
  rw [Nat.zero_add,e.steps_eq] at tr
  exact tr
end Execution

theorem prefixIn (h : Compatible a F m) :
    PrefixIn text m (ticks a (ref F)) (writes (a.draw d r)) := by
  rintro P s rfl live site
  obtain ⟨_,_,_,_,e⟩ := execute h live site
  exact e.written

theorem release (h : Compatible a F s.mem) (live : s.halted = false)
    (site : At P s.pc (image s.pc)) :
    let q := ref F
    let price := polynomial a q s.pc
    let E := writes (a.draw d r)
    ∃ t out mid ret, Execution a F P s t out mid ret ∧
      FlagImage.Stage P s (stepBound a q + price) (CVP.Poisson.uniform (Maps (15*d) r))
        (fun M => Delivery a (F M) (a.bases d r) (s.pc+130) price E P s M)
        (TapeRAM.exits (MatrixDraw.law d r) ret (ticks a q)) ∧
      PrefixIn text s.mem (ticks a q) E ∧ TapeRAM.PrefixSafe P s (ticks a q) price E ∧
      ∀ M, Trace P s (ret M) (ticks a q) (15*d*r) E := by
  intro q price E
  obtain ⟨t,out,mid,ret,e⟩ := execute h live site
  refine ⟨t,out,mid,ret,e,⟨Flow.exact_run e.physical
    ((ticks_le e.entry.valid).trans (Nat.le_add_right ..)),TapeRAM.exits_value ..,?_⟩,
    prefixIn h,resources e.physical (fun M => (e.delivery M).live) e.time e.written,e.trace⟩
  intro x hx
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact ⟨e.delivery M,(e.time M).trans (Nat.add_le_add_left (Nat.le_add_left ..) _)⟩

end Family

#print axioms Entry.agree
#print axioms Entry.price_eq
#print axioms Family.release
end CVPRelease.TreeHead
